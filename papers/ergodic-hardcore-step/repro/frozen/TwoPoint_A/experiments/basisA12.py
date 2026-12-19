"""Small algebraic checks. Run with -B."""
from fractions import Fraction as F
from math import comb
import certA12 as c
if not __debug__: raise RuntimeError("Run without -O")
def bern(a):
    p=len(a)-1
    return [sum(a[j]*F(comb(k,j),comb(p,j)) for j in range(k+1)) for k in range(p+1)]
for j in c.B:
    s=0
    for t in range(0,44,2):
        y=c.bpiece(j,5,t)
        a=[q*F(6,2*min(j+1,6))*2**k for k,q in enumerate(y)]
        u=bern(a)
        assert min(u)>=0 and max(u)<=3
        assert max(abs(z-v)*F(5,2) for z,v in zip(u,u[1:]))<=15
        s+=sum(u)*F(2,6)
    assert s==1
for j in range(4):
    L=[]
    for i in range(5):
        a=[F(1)]
        for t in range(5):
            if i!=t:
                a=[((j-t)*x+y)/(i-t) for x,y in zip(a+[F(0)],[F(0)]+a)]
        s=1 if sum(x*F(1,2)**k for k,x in enumerate(a))>0 else -1
        L.append([s*x for x in a])
    B=[sum(x) for x in zip(*L)]
    for k in range(4):
        a=c.shift(B,F(k,4))
        assert max(bern([x*F(1,4)**j for j,x in enumerate(a)]))<=3
for d in range(5):
    v=[x**d for x in range(5)]
    for i in range(17):
        assert c.five(v,2,i-8,4)==24*4**(4-d)*i**d
print('B-spline integrals, nonnegativity and first derivative. Five-node constants and polynomial reproduction passed.')
for d in range(5):
    for j in range(4):
        a=[x**d for x in range(5)]
        b=[]
        for m in range(5):
            b.append(c.five(a,2,j-2,1))
            a=c.diff_five(a)
        p,q,r,s,t=b
        u=[24*p,24*q-12*r+8*s-6*t,12*r-12*s+11*t,4*s-6*t,t]
        for k,y in enumerate(bern(c.shift([0]*d+[1]+[0]*(4-d),j))):
            assert 24*24*12*y==sum(u[l]*comb(k,l)*(12//comb(4,l)) for l in range(k+1))
for shift in (0,1):
    v=[1]
    for m in range(1,6+shift):
        v=[(m-1+i+shift)*x+y for i,(x,y) in enumerate(zip(v+[0],[0]+v))]
    if shift:
        assert v==[720*comb(6,d)//c.fac(d) for d in range(7)]
    else:
        assert v==[0,120,240,120,20,1]
print('Difference to Bernstein and reciprocal-variable derivatives passed.')
