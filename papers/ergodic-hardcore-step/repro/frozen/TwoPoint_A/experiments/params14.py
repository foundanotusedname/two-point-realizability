"""Enclose the drift using exact rational integrals and verify the reserves."""
from grid14 import *
from functools import lru_cache
@lru_cache(None)
def xmom(m):
    return sum(Fr((-1)**i*comb(6,i)*(3-i)**(m+6)*fac(m),fac(m+6)) for i in range(7))
assert xmom(0)==1 and xmom(1)==0 and xmom(2)==Fr(1,2)
@lru_cache(None)
def inv(i,p):
    a=1+(i+3)*h
    assert 3*h/a<Fr(1,8)
    return sum(Fr((-1)**k*comb(k+p-1,k))*xmom(k)*(h/a)**k for k in range(23))/a**p
@lru_cache(None)
def ymom(j,m):
    return sum(v*Fr(fac(d)*fac(m),fac(d+m+1))*(2*(j+1)-u)**(d+m+1) for u,d,v in B[j])
def drift(i,j):
    a=1+(i+3)*h
    b=inv(i,1)
    if j==-1:r=b*D0**2/3
    else:
        assert ymom(j,0)==1
        z=1+h*(2*(j+1)-ymom(j,1))
        z2=z*z+h**2*(ymom(j,2)-ymom(j,1)**2)
        r=a-2*z+b*z2
    return Fr(1,3)-a/12-r/4-inv(i,3)*ze/4
ze=sum(Fr(5*(-1)**(k-1),2*k**3*comb(2*k,k)) for k in range(1,35))
# check by the Euler transformed eta series as well
ez=sum(sum(Fr((-1)**l*comb(n,l),(l+1)**3) for l in range(n+1))/2**(n+1) for n in range(75))*Fr(4,3)
assert abs(ze-ez)<Fr(1,10**19)
A0=Fr(706,491)
def params():
    T=10**15
    # round per term to avoid large unrelated denominators
    drift0=sum((res+w)*int(drift(i,j)*10**20) for i,j,res,w,*_ in records)
    v=Fr(drift0,W*10**20)
    drop=drift(34,-1)-drift(34,0)
    print('drift x1e15, decrease x1e6',int(v*T),int(drop*10**6))
    assert 8*10**3+2 < v*T < 9*10**3-2 and drop>Fr(1,5)+Fr(1,T)
    rec={(i,j):res for i,j,res,*_ in records}
    assert len(rec)==len(records)
    for i in range(5,37):
        assert rec[i,-1]/Fr(W)-Fr(5,10**11)>Fr(449,10000)*h*D0
    for i in range(20,27):
        for j in range(10):
            assert Fr(rec[i,j],W)>Fr(9,1000)*h**2*2*min(j+1,6)/6
    assert (A0-1)/h>Fr(89,10) and (2*A0-1)/h<Fr(387,10)
    assert 25*h<Fr(122,100) and 27*h>Fr(131,100) and A0<1+10*h
    assert (Fr(17,10)**5+Fr(7,10)**5)/120<Fr(13,100)
    print('reserved m at least .039, m0 at least .009')
    # total contribution of the two transferred probability components
    u=0
    for n in range(1,CUT):
        for k in range(1,n+2):
            if k*(1+34*h)-Fr(21,10)>n+1 or k*(1+40*h)+Fr(21,10)<n:continue
            u+=Fr(21,k)*2*(1+c1*Fr(21,20)+c2*Fr(21,10)**2/4)
    print('transfer x1e12',int(u*50)+1,flush=True)
    assert u*50<12000000
    assert Fr(449,10000)*Fr(87,100)>Fr(39,1000)
    assert c1<10 and c2<51 and D0>Fr(24,100)
if __name__=='__main__':params()
