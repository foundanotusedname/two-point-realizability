"""Exact TV bound for the inverse convolution measure. No numerical input."""
from math import comb, factorial as fac
from fractions import Fraction as F
from collections import defaultdict
if not __debug__:raise RuntimeError("Run without -O")
# polynomials in the basis (x-i)_+^j/j!. R has degree 2, knots 0,1,2.
R={(0,0):F(3,4),(0,1):F(-3,8),(0,2):F(-9,2),
   (1,0):F(2),(1,1):F(9,2),(1,2):F(6),
   (2,0):F(-1,2),(2,1):F(-9,8),(2,2):F(-3,2)}
def conv(a,b):
    c=defaultdict(F)
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            c[i+k,j+l+1]+=x*y
    return c
def tv(a):
    p=max(j for i,j in a)
    k=max(i for i,j in a)
    ans=0
    for n in range(k+1):
        u=[sum(y*(n-i)**(j-l)/fac(j-l)/fac(l) for (i,j),y in a.items() if n>=i and j>=l) for l in range(p+1)]
        if n==k:assert not any(u)
        for h in range(4):
            b=[sum(u[l]*comb(l,t)*h**(l-t)/4**l for l in range(t,p+1)) for t in range(p+1)]
            ans+=sum(abs(sum(F(b[l])*comb(j,l)/comb(p,l) for l in range(j+1))) for j in range(p+1))/4/(p+1)
    return ans
q=R
v=defaultdict(F)
for k in range(1,9):
    for a,x in q.items():v[a]+=(-1)**k*x
    q=conv(q,R)
u,t=tv(v),tv(q)
print("ceil TV x 1e6", -(int((-u*10**6)//1)),-(int((-t*10**6)//1)))
assert t<1 and (1+u)/(1-t)<2
print("inverse total variation < 2")
