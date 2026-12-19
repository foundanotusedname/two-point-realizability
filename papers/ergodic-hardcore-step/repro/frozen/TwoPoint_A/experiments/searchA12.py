"""Floating discovery only. Run from TwoPoint_A. Does not change the witness."""

import numpy as np
from math import pi
from scipy.special import zeta,roots_legendre
from scipy.interpolate import BSpline
from scipy.optimize import linprog
from scipy import sparse
from scipy.sparse import csr_matrix
def grids(N=28,n=14,p=4,amin=1.,amax=pi):
    A=np.linspace(amin,amax,N+1)
    Z=np.linspace(1,amax,n+1)
    D=lambda x:np.r_[[x[0]]*p,x,[x[-1]]*p]
    KA=D(A);KZ=D(Z)
    def vect(T):
        return BSpline(T,np.diag((p+1)/(T[p+1:]-T[:-p-1])),p,extrapolate=False)
    ba=vect(KA)
    bz=vect(KZ)
    # exclude all shoulder splines for a
    i,j=np.where((KA[p:-2*p-1,None]+1.e-9>=KZ[None,p+1:]))
    i+=p
    # return mesh of cells, coefficients, quadrature
    return A,Z,ba,bz,i,j
def ev(b,x):
    return np.nan_to_num(b(x))
def leg(a,b,m):
    u,w=roots_legendre(m)
    return a[...,None]+(b-a)[...,None]*(u+1)*.5, (b-a)[...,None]*w*.5
def calc(r,N=28,n=14,p=4,mx=7,amin=1.,amax=pi,crossorder=8):
    A,Z,ba,bz,i,j=grids(N,n,p,amin,amax)
    R=r.max(); nr=len(r)
    X=r[:,None]
    E=np.zeros((nr,ba.c.shape[0]))
    # linear density integral via acosh substitution
    for k in range(1,int(R*amax/pi)+1):
        ids=np.where(r>k*pi/amax)[0]
        v=k*pi/r[ids]
        L=np.arccosh(np.maximum(A[None,:]/v[:,None],1.))
        u,w=leg(L[:,:-1],L[:,1:],crossorder)
        z=v[:,None,None]*np.cosh(u)
        f=np.where(w>0)
        B=BSpline.design_matrix(np.clip(z[f],amin,amax),ba.t,p)
        J=csr_matrix((w[f]*2,(ids[f[0]],np.arange(len(f[0])))),shape=(nr,len(f[0])))
        E+=(J@B).toarray()*np.diag(ba.c)
    M=X-E[:,i]
    ak,aw=leg(A[:-1],A[1:],p+2)
    zk,zw=leg(Z[:-1],Z[1:],p+2)
    def moments(u,t,b):
        return np.array([((u**k*t).ravel()@ev(b,u.ravel())) for k in [-3,-1,1,2]])
    am=moments(ak,aw,ba)[:,i]
    zm=moments(zk,zw,bz)[:,j]
    U=1/3-zeta(3)*am[0]/4-am[2]/12-(am[2]-2*zm[2]+zm[3]*am[1])/4
    def side(r,k,plus):
        if k==0:return ev(bz,r)[:,j]
        u=1 if plus else -1
        # r=ka + u*z
        knots=np.concatenate([u*(r[:,None]-k*A[None,:]),np.broadcast_to(Z,(len(r),len(Z)))],axis=1)
        knots=np.sort(np.clip(knots,Z[0],Z[-1]),axis=-1)
        x,w=leg(knots[:,:-1],knots[:,1:],p+1)
        y=r[:,None,None]-u*x
        f=np.where((w>1e-16) & (y>=k*amin) & (y<=k*amax))
        if not len(f[0]):return np.zeros((len(r),len(i)))
        zz=ev(bz,x[f])
        aa=ev(ba,np.clip(y[f]/k,amin,amax))
        T=np.zeros((len(r),len(i)))
        for h in np.unique(j):
            hit=j==h
            rows=np.flatnonzero(zz[:,h]>0)
            B=csr_matrix(((zz[rows,h]*w[f][rows])/k,(f[0][rows],np.arange(len(rows)))),shape=(len(r),len(rows)))
            T[:,hit]=B@aa[rows[:,None],i[None,hit]]
        return T
    Q=[]
    for k in range(1,int(R/amin)+3):
        ids=np.where((r>=(k-1)*amin+1.-1.e-8)&(r<=(k+1)*amax-1+1.e-8))[0]
        if not len(ids) and k>mx:continue
        B=ev(ba,r[ids]/k)[:,i]/k
        g=(side(r[ids],k-1,True)+side(r[ids],k+1,False)-2*B)*.25
        M[ids]-=B+g
        if k<=mx:
            T=np.zeros_like(M)
            T[ids]=g
            Q.append(csr_matrix(np.where(abs(T)<1e-13,0,T)))
    return M,sparse.hstack(Q,format='csr'),U,i,j
def lp(r,M,Q,U,bud=.5,cost=1,blocks=1,limit=160,prn=True):
    m=M.shape[1]
    k=Q.shape[1]//m
    I=sparse.eye(m)
    D=sparse.hstack([I]*k)
    S=sparse.hstack([M,Q,-Q])
    bid=np.floor((r-1)*blocks).astype(int)
    L=bid.max()+1
    B=csr_matrix((np.ones(len(r)),(np.arange(len(r)),bid)),shape=(len(r),L))
    B=sparse.diags(r**(-cost))@B
    A=sparse.vstack([sparse.hstack([S,-B]),sparse.hstack([-S,-B]),sparse.hstack([-bud*I,D,D,sparse.csr_matrix((m,L))])])
    E=sparse.hstack([np.array([np.ones(m),U]),sparse.csr_matrix((2,A.shape[1]-m))])
    c=np.r_[np.zeros(m*(1+2*k)), (1.+np.arange(L)/blocks)**(-cost)/blocks]
    print('model',A.shape,A.nnz,flush=True)
    ans=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=E,b_eq=[1,0],method='highs-ipm',options={'time_limit':limit,'ipm_optimality_tolerance':1.e-9})
    if not ans.success:
        print(ans.message)
        return
    z=ans.x;w=z[:m];v=z[m:-L].reshape(2,k,-1)
    if prn:
        print('cost',ans.fun,'used',v.sum((0,2)).round(5),'mass',v.sum())
        print('err',z[-L:].round(6))
    return w,v[0]-v[1]
def run(N,n,p,mx,bud=.5,dr=.12,R=20,cost=1,blocks=1,tag=None):
    r=np.unique(np.r_[np.arange(1.,2.8,dr/12),np.arange(2.8,4.55,dr/9),np.arange(4.55,7.8,dr/4),np.arange(7.8,15.,dr/2),np.arange(15.,R,dr)])
    M,Q,U,i,j=calc(r,N,n,p,mx)
    result=lp(r,M,Q,U,bud,cost,blocks)
    if result is not None:
        w,v=result
        print('a weights',np.bincount(i,w).round(4))
        if tag: np.savez(tag,w=w,v=v,N=N,n=n,p=p,mx=mx)
    return result

def quantize(i,j,w,v,p=5):
    data=[]
    for l in range(len(i)):
        b=[round(10**13*float(x)) for x in v[:,l]]
        wt=max(0,round(10**13*float(w[l])),2*sum(map(abs,b)))
        if wt: data.append([int(i[l])-p,int(j[l]),wt,*b])
    return data

if __name__ == '__main__':
    from pathlib import Path
    import json
    w,v=run(44,22,5,11,.50,.195,54,0,1)
    i,j=grids(44,22,5)[4:]
    data=quantize(i,j,w,v)
    fixed=json.loads(Path(__file__).with_name('mixA12.json').read_text())
    print('new records, weight, identical to frozen table',len(data),sum(x[2] for x in data),data==fixed)
    print('Different solver versions may select different minimizers. Frozen certificate uses mixA12.json only.')
    print(json.dumps(data))
