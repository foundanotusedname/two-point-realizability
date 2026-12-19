"""Explore reserves with uniform d and a separate contact component."""
from searchA12 import *
from pathlib import Path
import json
def extra(r,N=44,p=5,lo=5,hi=38):
    A,Z,ba,bz,i,j=grids(N,N//2,p)
    h=A[1]-1
    D=lo*h
    w=np.zeros(N+p)
    w[p+lo:p+hi+1]=h
    g=BSpline(ba.t,ba.c@w,p)
    H=g.antiderivative()
    def G(a):return g(np.clip(a,1,pi))
    def F(a):return H(np.clip(a,1,pi))
    x,t=leg(A[:-1],A[1:],8)
    y=D*g(x)*t
    mass=y.sum()
    U=(y*(1/3-zeta(3)*x**(-3)/4-x/12-D**2/x/12)).sum()
    E=r*mass
    for k in range(1,int(r.max())+2):
        ids=np.flatnonzero(r>=k)
        if not len(ids):continue
        v=k*pi/r[ids]
        L=np.arccosh(np.maximum(A[None,:]/v[:,None],1.))
        u,w=leg(L[:,:-1],L[:,1:],10)
        z=v[:,None,None]*np.cosh(u)
        E[ids]-=(2*w*D*G(z)).sum((1,2))
        E[ids]-=.5*D*G(r[ids]/k)/k
        E[ids]-=.25*(F((r[ids]+D)/k)-F((r[ids]-D)/k))
    return E,mass,U
def diag():
    r=np.unique(np.r_[np.arange(1.,2.8,.195/12),np.arange(2.8,4.55,.195/9),np.arange(4.55,7.8,.195/4),np.arange(7.8,15.,.195/2),np.arange(15.,45,.19),np.arange(45.,130.,.33)])
    M,Q,U,i,j=calc(r,44,22,5,11)
    I=i-5
    h=(pi-1)/44
    # contact weights. m≈0.02 over rectangle [1,1.5] x [1.8,2.1]
    w0=(I>=16)*(I<=21)*(j<=8)*.02*h*h*np.minimum(2*(j+1),12)/6
    # add special columns: constant length-4 block with iid signs per block
    from itertools import product
    def build(L):
        vec=set()
        for seq in product([1,-1],repeat=L-1):
            u=[1,*seq]
            vec.add(tuple(sum(a*b for a,b in zip(u,u[k:])) for k in range(1,L)))
        return [np.r_[np.array(v)/L,np.zeros(12-L)] for v in sorted(vec)]
    VA=np.array([build(4)[-1]])
    VA=np.array([[.75,.5,.25,*([0]*8)],[-.75,.5,-.25,*([0]*8)]])
    from scipy.sparse import eye
    def solve(E,m,t,d,boost):
        T=M+(d*E+M@w0)[:,None]/(1-d*m-w0.sum())
        u=U+(d*t+U@w0)/(1-d*m-w0.sum())
        if not boost:return lp(r,T,Q,u,.5,0,1,120,False)
        b=T.shape[1]
        I=eye(b)
        k=Q.shape[1]//b
        J=sparse.hstack([I]*k)
        V=sparse.kron(VA.T,I)
        S=sparse.hstack([T,Q,-Q,Q@V])
        bid=np.floor(r-1).astype(int)
        L=bid.max()+1
        B=csr_matrix((np.ones(len(r)),(np.arange(len(r)),bid)),shape=(len(r),L))
        A=sparse.vstack([sparse.hstack([S,-B]),sparse.hstack([-S,-B]),sparse.hstack([-I,2*J,2*J,sparse.hstack([I]*len(VA)),sparse.csr_matrix((b,L))])])
        C=sparse.hstack([np.array([np.ones(b),u]),sparse.csr_matrix((2,A.shape[1]-b))])
        cost=np.r_[np.zeros(A.shape[1]-L),np.ones(L)]
        print('big model',A.shape,A.nnz,flush=True)
        ans=linprog(cost,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=C,b_eq=[1,0],method='highs-ipm',options={'time_limit':400,'ipm_optimality_tolerance':1.e-10})
        if not ans.success:
            print(ans.message);return
        z=ans.x
        return z[:b], z[b:b*(1+2*k)].reshape(2,k,-1), z[b*(1+2*k):-L].reshape(len(VA),b)
    for d0,d,boost in [(5,.023,False),(5,.046,True)]:
        E,m,t=extra(r,lo=d0)
        print('d',d0,'reserve',d,'mass',d*m,'contact',w0.sum(),flush=True)
        a=solve(E,m,t,d,boost)
        if a is not None:
            fac=1-d*m-w0.sum()
            if boost:
                w,s,b=[x*fac for x in a]
                v=s[0]-s[1]+VA.T@b
            else:
                w,v=[x*fac for x in a];b=np.zeros((len(VA),len(w)));s=np.stack([v.clip(min=0),(-v).clip(min=0)])
            np.savez('wide13_'+str(d0)+'_'+str(d)+'.npz',w=w,v=v,q=s,b=b,VA=VA,w0=w0,d=d,d0=d0)
            ERR=abs(M@(w+w0)+Q@v.ravel()+E*d)
            print('max',ERR.max(),'sum sup',sum(max(ERR[(r>=k)&(r<k+1)]) for k in range(1,54)),flush=True)
if __name__=='__main__':diag()
