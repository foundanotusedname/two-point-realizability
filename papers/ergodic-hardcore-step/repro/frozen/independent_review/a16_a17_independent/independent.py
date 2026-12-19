"""Independent enclosures for the row law and scalar interfaces. Standard library only.

Run with py -3 -B independent.py from any working directory. Reads mixA14.json
only. Does not import the source verification programs. All comparisons exact.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from functools import cache
import hashlib
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
table = Path(__file__).resolve().parents[2]/"TwoPoint_A"/"experiments"/"mixA14.json"
raw = table.read_bytes()
data = json.loads(raw)
print("mixA14.json sha256", hashlib.sha256(raw).hexdigest())
weight = sum(p+w for i,j,p,w,*_ in data)
assert weight == 10000000009549612
mass = {(i,j):F(p,weight) for i,j,p,*_ in data}
assert len(data) == len(mass) == 274
for row in data:
    i,j,p,w,*parts = row
    assert len(parts)==16 and all(type(x)==int for x in row)
    assert 2<=i<=38 and ((j==-1 and i>=5) or (0<=j and 2*(j+1)<=i))
    assert min(p,w,*parts[:4])>=0 and sum(parts[:4])+2*sum(map(abs,parts[4:]))<=w

# pi/4 = 2 atan(1/3)+atan(1/7), by the addition law with both angles in (0,pi/2).
def atan_interval(n):
    low = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(64))
    return low,low+F(1,129*n**129)
a,b = atan_interval(3)
c,d = atan_interval(7)
pi_lo,pi_hi = 8*a+4*c,8*b+4*d
q = 10**45
top = int(q*pi_lo)
assert top == int(q*pi_hi)
h = F(top-q,44*q)
D = 5*h
A = F(706,491)
assert 1+D < A < 2*A < pi_lo
assert 1+44*h+F(1,10**47)<pi_lo
assert (1+44*h)*(1+F(1,10**220))<pi_lo
print("weights, support OK",len(data),weight,"floor(10^45*pi)",top)

# Bounds on log x via positive atanh series, each term rounded down.
# x in [1,pi], hence t=(x-1)/(x+1)<0.53. Tail < 1/S.
S = 10**55
nlog = 108
assert 2*F(53,100)**(2*nlog+1)/(1-F(53,100)**2)<F(1,S)
@cache
def log_interval(i):
    x=1+i*h
    t=(x-1)/(x+1)
    assert 0<=t<F(53,100)
    tpow=t
    lo=0
    for k in range(nlog):
        lo+= (2*S*tpow.numerator)//((2*k+1)*tpow.denominator)
        tpow*=t*t
    return F(lo,S),F(lo+nlog+1,S)

# Integrate a^{-p} on the unit six-cube by six applications of the FTC.
# The primitives used are x^5 log(x)/120 and x^3 log(x)/12 respectively.
@cache
def inverse(i,p):
    lo=hi=0
    for k in range(7):
        x=1+(i+k)*h
        c=(-1)**k*comb(6,k)*x**(6-p)
        l,u=log_interval(i+k)
        lo+=min(c*l,c*u)
        hi+=max(c*l,c*u)
    denom={1:120,3:12}[p]*h**6
    assert 0<lo<=hi<denom
    return lo/denom,hi/denom

# On [N,infinity) the trapezoid error for x^{-3} lies in [0,3/(8*N^4)]
# by convexity and the kernel t(1-t)/2 on every unit interval.
N=100000
zlo=F(sum(S//k**3 for k in range(1,N)),S)+F(1,2*N**2)+F(1,2*N**3)
zhi=zlo+F(N,S)+F(3,8*N**4)
assert F("1.20205") < zlo < zhi < F("1.20206")

# The normalized B-spline is the distribution of the knot average with
# Dirichlet(1,...,1) weights. Only its first two moments enter here.
def drift(i,j):
    mean=1+(i+3)*h
    if j==-1:
        constant=F(0)
        coeff=D**2/3
    else:
        knots=[F(1)+2*h*max(0,j+k-5) for k in range(7)]
        constant=mean-F(2,7)*sum(knots)
        coeff=(sum(knots)**2+sum(t*t for t in knots))*F(1,56)
    l,u=inverse(i,1)
    v,w=inverse(i,3)
    main=F(1,3)-mean/12-constant/4
    low,high=main-(coeff*u+zhi*w)/4,main-(coeff*l+zlo*v)/4
    assert type(low) is F and type(high) is F and low<high
    return low,high

def outward(name,l,u,digits):
    scale=10**digits
    assert type(l) is F and type(u) is F and l<=u
    left=l.numerator*scale//l.denominator
    right=-((-u.numerator*scale)//u.denominator)
    assert left<=l*scale<=u*scale<=right
    print(name,"between",left,"and",right,"times 10^-"+str(digits))
gl=gu=0
for i,j,p,w,*_ in data:
    low,high=drift(i,j)
    gl+=(p+w)*low/weight
    gu+=(p+w)*high/weight
l,u=drift(34,-1)
v,w=drift(34,0)
dl,du=l-w,u-v
assert gl<gu and dl<du
outward("gamma",gl,gu,15)
outward("Delta",dl,du,6)
outward("theta",gl/du,gu/dl,15)
assert F(8,10**12)<gl<=gu<F(9,10**12) and F(1,5)<dl<=du<10
assert F(8,10**13)<gl/du<=gu/dl<F(5,10**11)

# The same reserve must work for every allowed orientation transfer.
near=min(mass[i,j]*6/(h*h*2*min(j+1,6)) for i in range(20,27) for j in range(10))
far=min((mass[i,-1]-(F(5,10**11) if i==34 else 0))/(h*D) for i in range(5,37))
loss=(F("1.7")**5+F("0.7")**5)/120
assert 25*h<F("1.22")<F("1.31")<27*h and A<1+10*h
assert (A-1)/h>F("8.9") and (2*A-1)/h<F("38.7")
assert near>=F(".009") and loss<F(".13") and far>=F(".0449")
assert far*(1-loss)>F(".039063")
outward("minimum near coefficient",near,near,10)
outward("far density lower estimate",far*(1-loss),far*(1-loss),10)

# R17 (expanded radius); exact comparisons with b allowed to move only
# by 10^-220. This is distinct from checking the original radius.
P,star,eps,db= [F(1,10**k) for k in (100,95,180,220)]
assert (3*P+star)*500<F(".000063")
assert 2*10**33*eps<P/160
ang=8*10**21*10**26*eps/P
assert ang<1 and 10**8*P*ang<10**57*eps
u=10**30*(db+2*P)+10**32*star+(10**26+10**57)*eps
assert u<F(1,10**60) and gl/du>5*u and gu/dl+5*u<F(5,10**11)
inc=(1+5*10**30)*u
assert inc<F(1,10**28)
assert F(17,10**6)+inc<F(".009")*F(".09")/8
assert F(266,10**6)+62*201*inc<F(".039")*D/32
assert F(1,8)+F(1,16)+F(1,32)+F(1,16)==F(9,32)
print("R17 budgets OK; 10^60 times perturbation of U below", -((-u*10**66)//1),"/ 10^6")
# L>=100, sqrt(3)>17/10. Union bound after the torus shift.
assert (1-F(3,85))**2>F(9,10)
reserve=F(".8")*(star/2)**2*F(".31")**2
reject=16*130*10**194*2*db
assert reserve>=F(1,10**194) and 8*10**194*2*db<1 and reject<F(1,2)
outward("center pair lower estimate",reserve,reserve,195)
outward("competitor upper estimate",reject,reject,25)
print("All interval assertions passed.")
