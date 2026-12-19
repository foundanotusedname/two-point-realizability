"""Floating search for the compensated error. Diagnostics only."""
from searchA12 import *
from time import perf_counter
from pathlib import Path
import sys
from scipy.special import zeta
from scipy.sparse import eye
def samples(R=115,level=1.):
    return np.unique(np.concatenate([np.arange(a,b,step*level) for a,b,step in [(1.,2.9,.017),(2.9,4.8,.032),(4.8,9.,.06),(9.,17.,.113),(17.,36.,.175),(36.,R,.285)]]))
def table(r,N=44,p=5,mx=12,dl=5,D=.25):
    n=N//2; h=(pi-1)/N;dd=dl*h
    A,Z,ba,bz,i,j=grids(N,n,p)
    # an extra column per i>=dl. independent d uniform in [0,dd]
    m0=len(i)
    ii=np.r_[i,np.arange(dl+p,N)]
    kx=len(ii)
    b1=9/(4*D); b2=3/D**2
    # integrate across lines with substitution a=v cosh u
    ma=np.zeros((len(r),len(ba.c)))
    for k in range(1,int(max(r))+1):
        ids=np.where(r>k)[0]
        v=k*pi/r[ids]
        L=np.arccosh(np.maximum(A[None,:]/v[:,None],1.))
        u,w=leg(L[:,:-1],L[:,1:],9)
        f=np.where(w>0)
        rr=ids[f[0]]
        t=u[f];ch=np.cosh(t);sh=np.sinh(t)
        z=v[f[0]]*ch
        q=r[rr]
        fac=2+2*b1*q*sh**2/ch**2+b2*q**2*(sh**2/ch**2-t*sh/ch**3)
        B=BSpline.design_matrix(np.clip(z[f],1,pi),ba.t,p) if False else BSpline.design_matrix(np.clip(z,1,pi),ba.t,p)
        J=csr_matrix((w[f]*fac,(rr,np.arange(len(rr)))),shape=(len(r),len(ba.c)*0+len(rr)))
        ma+=(J@B).toarray()*np.diag(ba.c)
    a,w=leg(A[:-1],A[1:],p+3)
    z,t=leg(Z[:-1],Z[1:],p+3)
    def moments(u,t,b):
        return np.array([((u**k*t).ravel()@ev(b,u.ravel())) for k in [-3,-1,1,2]])
    am=moments(a,w,ba)
    zm=moments(z,t,bz)
    gamma=1/3-zeta(3)*am[0,ii]/4-am[2,ii]/12
    gamma[:m0]-=(am[2,i]-2*zm[2,j]+zm[3,j]*am[1,i])/4
    gamma[m0:]-=am[1,ii[m0:]]*dd**2/12
    x=r[:,None]
    M=x+b1*(x**2-1)/2+b2*(x**3-3*x+2)/6-ma[:,ii]
    print('cross',perf_counter()-start,len(r),len(ii),flush=True)
    ab=[ba,ba.antiderivative(),ba.antiderivative(2),ba.antiderivative(3)]
    zb=[bz,bz.antiderivative(),bz.antiderivative(2)]
    def part(b,u,k,plus):
        # density+cdf+stop loss; extend above right endpoint analytically
        up=np.clip(u,1,pi)
        v=np.maximum(u-pi,0)[:,None]
        a0,a1,a2=[g(up) for g in b[:3]]
        if plus:
            a3=b[3](up)
            return (a1+b1*k*(a2+v*a1)+b2*k*k*(a3+v*a2+.5*v**2*a1))*(u>=1)[:,None]
        return a0*((u>=1)&(u<=pi))[:,None]/k+(b1*a1+b2*k*(a2+v*a1))*(u>=1)[:,None]
    def side(r,k,sg):
        if k==0:return part(zb,r,1,False)[:,j]
        knots=np.concatenate([sg*(r[:,None]-k*A[None,:]),np.broadcast_to(Z,(len(r),len(Z)))],axis=1)
        knots=np.sort(np.clip(knots,Z[0],Z[-1]),axis=-1)
        x,w=leg(knots[:,:-1],knots[:,1:],p+2)
        y=r[:,None,None]-sg*x
        f=np.where((w>1.e-15)&(y>=k))
        if not len(f[0]):return np.zeros((len(r),m0))
        zz=bz(x[f]);aa=part(ab,y[f]/k,k,False)
        T=np.zeros((len(r),m0))
        for zidx in np.unique(j):
            hit=j==zidx
            rows=np.flatnonzero(zz[:,zidx]>0)
            B=csr_matrix((zz[rows,zidx]*w[f][rows],(f[0][rows],np.arange(len(rows)))),shape=(len(r),len(rows)))
            T[:,hit]=B@aa[rows[:,None],i[None,hit]]
        return T
    Q=[]
    for k in range(1,int(r.max())+1):
        done=r>=(k+1)*pi-1
        M[done]-=b1+b2*(r[done,None]-k*am[2,ii])
        ids=np.flatnonzero((r>=k)&(~done))
        if not len(ids) and k>mx:continue
        u=r[ids]
        B=part(ab,u/k,k,False)[:,ii]
        g=np.empty_like(B)
        g[:,:m0]=(side(u,k-1,1)+side(u,k+1,-1)-2*B[:,:m0])*.25
        g[:,m0:]=((part(ab,(u+dd)/k,k,True)-part(ab,(u-dd)/k,k,True))[:,ii[m0:]]/dd-2*B[:,m0:])*.25
        mask=(u[:,None]>(k+1)*A[ii-p+p+1]-1+1.e-10)|(u[:,None]<(k-1)*A[ii-p]+1-1.e-10)
        g[mask]=0
        M[ids]-=B+g
        if k<=mx:
            T=np.zeros_like(M)
            T[ids]=np.where(abs(g)<1e-10,0,g)
            Q.append(csr_matrix(T))
    return M,sparse.hstack(Q,format='csr'),gamma,ii-p,np.r_[j,[-1]*(kx-m0)]
def solve(r,M,Q,g,i,j,dl=5,N=44,p=5,alpha=.02,near=.02,boost=0,style=0,limit=240):
    h=(pi-1)/N
    m=len(i);k=Q.shape[1]//m
    w0=np.where(j==-1,alpha*h*h*dl*(i<=36),near*h*h*((i>=13)&(i<=26)&(j<=9))*np.minimum(2*j+2,12)/6)
    # weighted penalties; variables w, positive/negative lag, constant block coupons, intervals
    I=eye(m);J=sparse.hstack([I]*k)
    codes=[]
    for L in ([5,10] if boost==2 else ([5] if boost else [])):
        for sign in (1,-1):
            codes.append([sign**l*max(0,1.-l/L) for l in range(1,k+1)])
    VA=np.array(codes).reshape(-1,k)
    V=sparse.kron(VA.T,I,format='csr')
    S=sparse.hstack([M,Q,-Q,Q@V],format='csr')
    bid=np.floor(r-1).astype(int); L=bid.max()+1
    B=csr_matrix((np.ones(len(r)),(np.arange(len(r)),bid)),shape=(len(r),L))
    if style==1:B=sparse.diags(1./(1+np.sqrt(r)))@B
    Z=sparse.hstack([I]*len(VA)) if len(VA) else sparse.csr_matrix((m,0))
    A=sparse.vstack([sparse.hstack([S,-B]),sparse.hstack([-S,-B]),sparse.hstack([-I,2*J,2*J,Z,sparse.csr_matrix((m,L))])])
    C=sparse.hstack([np.array([np.ones(m),g]),sparse.csr_matrix((2,A.shape[1]-m))])
    cost=np.r_[np.zeros(A.shape[1]-L),np.ones(L)]
    if style==1:cost[-L:]/=1+np.sqrt(np.arange(1,L+1))
    rhs=np.r_[-M@w0,M@w0,np.zeros(m)]
    print('model',A.shape,A.nnz,alpha,near,boost,w0.sum(),flush=True)
    scale=1e4
    ans=linprog(cost,A_ub=A,b_ub=scale*rhs,A_eq=C,b_eq=scale*np.array([1-w0.sum(),-g@w0]),method='highs-ipm',options={'time_limit':limit,'ipm_optimality_tolerance':2.e-10,'primal_feasibility_tolerance':1e-7})
    if not ans.success:
        print(ans.message,flush=True);return
    z=ans.x/scale
    w=z[:m];q=z[m:m*(1+2*k)].reshape(2,k,m)
    b=z[m*(1+2*k):-L].reshape(len(VA),m)
    v=q[0]-q[1]+VA.T@b
    error=M@(w+w0)+Q@v.ravel()
    print('objective, worst, used, time',ans.fun/scale,abs(error).max(),b.sum(axis=1),perf_counter()-start,flush=True)
    print('sums x 1e6',[round(sum(z[-L:][a:b])*1.e6,3) for a,b in [(0,1),(1,3),(3,9),(9,30),(30,65),(65,L)]],flush=True)
    return dict(w=w,w0=w0,q=q,b=b,VA=VA,v=v,alpha=alpha,near=near,i=i,j=j,N=N,p=p,dl=dl,r=r,e=error,delta=g@(w+w0))
start=perf_counter()
def run(tag,N=44,p=5,mx=12,dl=5,R=113,level=1.,cases=((.02,.012,0),(.025,.01,1))):
    r=samples(R,level);D=(pi-1)*dl/N
    path=Path('table14_'+tag+'.npz')
    if path.exists():
        z=np.load(path);M=z['M'];Q=csr_matrix((z['q'],z['ind'],z['ip']),shape=(len(r),len(z['i'])*mx))
        g=z['g'];i=z['i'];j=z['j']
        assert np.array_equal(r,z['r']) and (z['d']==[N,p,mx,dl]).all()
    else:
        M,Q,g,i,j=table(r,N,p,mx,dl,D)
        print('matrix done',perf_counter()-start,flush=True)
        np.savez(path,M=M,q=Q.data,ind=Q.indices,ip=Q.indptr,g=g,i=i,j=j,r=r,d=[N,p,mx,dl])
    for a,f,b in cases:
        ans=solve(r,M,Q,g,i,j,dl,N,p,a,f,b)
        if ans is not None:np.savez('fit14_'+tag+'_'+str(a)+'_'+str(b)+'.npz',**ans)
if __name__=='__main__':run('base',dl=5,cases=((.028,.009,2),(.045,.01,2)))
