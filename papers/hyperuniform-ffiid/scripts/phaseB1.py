"""Exact rational checks for the box and replication theorems, Python 3.10+."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from math import prod,ceil,sqrt
from pathlib import Path

def lag(x,y):
    return tuple(b-a for a,b in zip(x,y))

def table(h,n,m,phi):
    V=phi*(1-phi)
    N=n**len(h)
    K=N//m
    w=F(prod(n-abs(j) for j in h),N)
    b=F(max(m-abs(h[0]),0),m) if not any(h[1:]) else F(0)
    return V*(K*b-w)/(K-1),V*(N*int(not any(h))-w)/(N-1)

def small(n,m,phi):
    Q=list(product(range(n),repeat=2))
    N=len(Q)
    for col in (0,1):
        k=m if not col else 1
        bins=sorted(set((i//k,j) for i,j in Q))
        assert (len(bins)*phi).denominator==1
        occ=Counter()
        cnt=0
        for chosen in combinations(bins,int(len(bins)*phi)):
            occupied=[x for x in Q if (x[0]//k,x[1]) in chosen]
            assert len(occupied)==N*phi
            occ.update(lag(x,y) for x in occupied for y in occupied)
            cnt+=1
        for h in product(range(-n+1,n),repeat=2):
            s=prod(n-abs(j) for j in h)
            c=F(occ[h],N*cnt)-phi**2*F(s,N)
            assert c==table(h,n,m,phi)[col]
        print("direct enumeration n,m,phi,column,atoms",n,m,phi,col,cnt)

def check(n,m,p,q):
    phi=F(p,q)
    assert n%(m*q)==0 and n>=2*(24*ceil(sqrt(q))+2)+2*q
    vals=[F(0),F(1,10**6),F(1,2),F(1)]
    v=phi*(1-phi)
    sums=[F(0) for t in vals]
    axis=[F(0) for t in vals]
    for h in product(range(-n+1,n),repeat=2):
        c0,c1=table(h,n,m,phi)
        for i,t in enumerate(vals):
            c=c0+t*(c1-c0)
            assert max(0,2*phi-1)<=phi*phi+c<=phi
            sums[i]+=c
            if h==(0,0):
                assert c==v
                continue
            expected=1 if t<1 and h[1]==0 and abs(h[0])<m else -1
            assert c*expected>0
            axis[i]-=h[0]*h[0]*c
    assert sums==[0]*len(vals)
    assert min(axis)>0
    # Deconvolve the axial autocorrelation Laurent polynomial exactly.
    arr=[table((x,0),n,m,phi)[0] for x in range(1-n,n)]
    filt=[m-abs(j) for j in range(1-m,m)]
    result=[]
    for j in range(len(arr)-len(filt)+1):
        z=arr[j]
        result.append(z)
        for i,a in enumerate(filt):
            arr[i+j]-=a*z
    assert not any(arr)
    inv=result[len(result)//2]
    assert inv==v/m
    a=min(phi,1-phi)
    bound=(a/m)*(1-a/m)
    assert bound-inv==a**2*(m-1)/(m*m)
    print("n m phi lags parameters inverse ergodic_bound gap",n,m,phi,(2*n-1)**2,len(vals),inv,bound,bound-inv)

def residues():
    num=0
    for D in range(2,14):
        def g(x):return x*(D-x)
        for m in range(2,5):
            for v in product(range(D),repeat=m):
                z=sum(v)%D
                diff=sum(map(g,v))-g(z)
                assert diff>=0 and (diff==0)==(sum(x>0 for x in v)<=1)
                num+=1
    print("residue tests",num)

if __name__=='__main__':
    small(4,2,F(1,4))
    small(3,3,F(1,3))
    residues()
    check(120,2,1,3)
    check(126,3,2,3)
    print('OK')
