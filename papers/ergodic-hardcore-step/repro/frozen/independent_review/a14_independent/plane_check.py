"""Independent A14 exact checks. Run py -3 -B plane_check.py [--save].
Only --save writes plane_check.txt next to this file. Python 3.10+.
All printed intervals are rounded outwards using integer division.
"""
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import json
import sys
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve()
member = "TwoPoint_A/experiments/mixA14.json"
with ZipFile(here.parents[2] / "TwoPoint_A/A14-review.zip") as zf:
    assert zf.namelist().count(member) == 1
    data = zf.read(member)
rows = json.loads(data)
lines = ["Independent A14 checks with rational arithmetic",
         member + " sha256 " + sha256(data).hexdigest()]


def show(label, lo, hi=None, digits=22):
    hi = lo if hi is None else hi
    assert 0 <= lo <= hi
    scale = 10**digits
    def dec(k):
        return f"{k//scale}.{k%scale:0{digits}d}"
    lines.append(f"{label} in [{dec((lo*scale)//1)}, {dec(-((-hi*scale)//1))}]")


def atan_bounds(q):
    # An even number of terms ends with a negative term.
    n = 40
    a = sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))
    return a, a + Q(1, (2*n+1)*q**(2*n+1))


l5, u5 = atan_bounds(5)
l239, u239 = atan_bounds(239)
P = 10**45
p0 = (16*l5-4*u239)*P // 1
assert p0 == (16*u5-4*l239)*P // 1
h = Q(p0-P, 44*P)
D = 5*h
A = Q(706, 491)
I0, I1 = Q('2.22'), Q('2.31')
L = I1-I0
m0, m = Q('0.009'), Q('0.039')
assert 1+D < A < I0 < I1 < 2*A < Q(p0, P)
assert len(rows) == 274
assert all(len(r) == 20 and all(type(n) is int for n in r) for r in rows)
W = sum(r[2]+r[3] for r in rows)
assert W == 10000000009549612
reserve = {}
for i,j,p,w,*v in rows:
    assert (i,j) not in reserve and 2 <= i <= 38
    assert (j == -1 and i >= 5) or (j >= 0 and 2*(j+1) <= i)
    assert min(p,w,*v[:4]) >= 0 and sum(v[:4]) + 2*sum(map(abs,v[4:])) <= w
    reserve[i,j] = Q(p,W)
lines += [f"floor(pi*10^45) = {p0}", f"rows = {len(rows)}, W = {W}, all sign budgets pass"]


def knots(j):
    return [2*max(0,k-5) for k in range(j,j+7)]


def zeta3_bounds():
    # (j+1)^-3 = integral_0^1 x^j (log x)^2/2 dx.
    # Euler transformation of the alternating zeta series gives inner
    # differences in [0,1] by replacing x^j with (1-x)^k.
    n = 120
    eta = sum(sum(Q((-1)**j*comb(k,j), (j+1)**3) for j in range(k+1))
              / 2**(k+1) for k in range(n))
    return Q(4,3)*eta, Q(4,3)*(eta+Q(1,2**n))


zlo, zhi = zeta3_bounds()
# X = sum of six U(0,1) minus 3. Integrate (3-sum U)^q on the cube.
N = 42
mom = {q: sum((-1)**i * comb(6,i) * (3-i)**(q+6) for i in range(7))
       * Q(factorial(q),factorial(q+6)) for q in range(0,N,2)}
assert mom[0] == 1 and mom[2] == Q(1,2)


@cache
def inv(i,s):
    # Even terms through 40 for E[(c+hX)^(-s)]. All retained terms are
    # nonnegative. For q>=42 successive absolute majorants have ratio <1/2.
    c = 1+h*(i+3)
    r = Q('0.12')
    assert s in (1,3) and 3*h/c <= r and r*(N+3)/(N+1) < Q(1,2)
    val = sum(comb(s+q-1,q)*mu*(h/c)**q for q,mu in mom.items())/c**s
    err = 2*comb(N+2,2)*r**N
    return val, val+err


def gamma(i,j):
    c = 1+h*(i+3)
    if j == -1:
        constant, weight = Q(0), D**2/3
    else:
        # Normalized quintic spline moments from the seven-knot divided
        # difference of monomials of degrees 7 and 8, valid at repeated knots.
        t = knots(j)
        z1 = 1+h*sum(t)/7
        z2 = 1+2*h*sum(t)/7+h**2*(sum(t)**2+sum(x*x for x in t))/56
        constant, weight = c-2*z1, z2
    # E[d^2/a] = constant + weight*E[1/a].
    a,b = inv(i,1)
    u,v = inv(i,3)
    g = Q(1,3)-c/12-constant/4
    low, high = g-(weight*b+zhi*v)/4, g-(weight*a+zlo*u)/4
    assert isinstance(low,Q) and isinstance(high,Q) and low <= high
    return low, high


glo = ghi = 0
for i,j,p,w,*_ in rows:
    low, high = gamma(i,j)
    # Limit denominator growth with outward rounding before accumulation.
    S = 10**38
    glo += Q((low*S)//1,S)*(p+w)/W
    ghi -= Q((-high*S)//1,S)*(p+w)/W
u,v = gamma(34,-1)
x,y = gamma(34,0)
dlo,dhi = u-y,v-x
assert Q(8,10**12) < glo <= ghi < Q(9,10**12) and dlo > Q(1,5)
tlo,thi = glo/dhi,ghi/dlo
tmax = Q(5,10**11)
assert 0 < tlo <= thi < tmax < reserve[34,-1]
show("gamma0",glo,ghi,30)
show("Delta",dlo,dhi,30)
show("theta",tlo,thi,30)

# Bound missing translates of the order-six cardinal spline on the far block.
xa,xb = (A-1)/h, (2*A-1)/h
assert Q('8.9') < xa < 9 and 38 < xb < Q('38.7')
assert 25 < (I0-1)/h < (I1-1)/h < 27 and xa < knots(10)[0]
near = min(6*reserve[i,j]/(h*h*(knots(j)[-1]-knots(j)[0]))
           for i in range(20,27) for j in range(10))
far = min((reserve[i,-1]-(i==34)*tmax)/(h*D) for i in range(5,37))
omit = (Q('1.7')**5+Q('0.7')**5)/120
assert near >= m0 and far >= Q('0.0449') and omit < Q('0.13')
assert Q('0.0449')*Q('0.87') > m
show("x(A)",xa)
show("x(2A)",xb)
show("near minimum normalized reserve",near)
show("far minimum normalized reserve after worst-case transfer",far)
show("far certified lower bound with missing translates",far*(1-omit))

# At 1+ only j=0, k=1, the short displacement has nonzero limiting
# density. Its y density at 0+ is 3. Cross-row thresholds exceed one.
short = sum(p+w-Q(4,5)*(b-c)-Q(9,10)*(e-f)-v[0]
            for i,j,p,w,b,c,e,f,*v in rows if j==0)
e0 = 1-3*short/(4*h*W)
elo,ehi = e0-3*thi/(4*h),e0-3*tlo/(4*h)
assert elo > 0
lines.append(f"sum over j=0 of p+w-C1 = {short}")
show("E0(1+)",e0, digits=28)
show("E(1+)",elo,ehi,28)
lines += ["At r=1 the literal Pe is zero, so V(1)=E(1+)>0 under the right-limit convention.",
          "Set V(1)=BV(1)=0 for the causal representatives. No mass changes."]


def plus(a,b):
    return [(a[k] if k<len(a) else 0)+(b[k] if k<len(b) else 0)
            for k in range(max(len(a),len(b)))]


def reverse(a):
    # Coefficients of p(1-x).
    return [(-1)**k*sum(comb(m,k)*a[m] for m in range(k,len(a)))
            for k in range(len(a))]


def left(a,b):
    # Each polynomial lives on [0,1]. The lower triangle uses the beta integral.
    c = [Q(0)]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j+1] += x*y/Q((i+j+1)*comb(i+j,j))
    return c


def convolve(a,b):
    # Reflect both inputs to integrate the upper triangle on the next interval.
    c = [[] for _ in range(len(a)+len(b))]
    for i,p in enumerate(a):
        for j,q in enumerate(b):
            c[i+j] = plus(c[i+j],left(p,q))
            c[i+j+1] = plus(c[i+j+1],reverse(left(reverse(p),reverse(q))))
    return c


def midpoint(be):
    # de Casteljau, both sets of coefficients after bisection.
    if len(be) == 1:
        return be,be
    u,v = midpoint([(x+y)/2 for x,y in zip(be,be[1:])])
    return [be[0]]+u,v+[be[-1]]


def tv(a):
    total = Q(0)
    for p in a:
        d = len(p)-1
        be = [sum(p[m]*Q(comb(i,m),comb(d,m)) for m in range(i+1))
              for i in range(d+1)]
        parts = [q for b in midpoint(be) for q in midpoint(b)]
        # Bernstein basis functions are nonnegative with equal integrals.
        total += sum(abs(x) for b in parts for x in b)/(d+1)/4
    return total


# K = delta + k, B = delta + b for D=1. On x>=2, convolution
# of K with the affine density vanishes by its zero mass and first moment.
k = [[Q(-3,2)],[Q(1,2)]]
assert 1+sum(q[0] for q in k) == 0
assert sum((2*j+1)*q[0] for j,q in enumerate(k)) == 0
b = [[Q(9,4)+3*j,Q(3)] for j in range(3)]
kb = convolve(k,b)
R = [plus(plus(k[j] if j<2 else [], b[j]),kb[j]) for j in range(3)]
assert not any(R.pop())
assert R == [[Q(3,4),-Q(3,8),-Q(9,4)],[Q(1,8),-Q(3,8),Q(3,4)]]
p = R
s = [[] for _ in range(16)]
for j in range(1,9):
    for n,q in enumerate(p):
        s[n] = plus(s[n],[(-1)**j*x for x in q])
    p = convolve(p,R)
u,t = tv(s),tv(p)
assert u <= Q('0.832548') and t <= Q('0.038150') and (1+u)/(1-t) < 2
show("TV upper bound for T",u)
show("TV upper bound for R^9",t)
show("TV upper bound for inverse",(1+u)/(1-t))

# Downstream implications of the external uniform bounds in PLANE_A14.
lines += ["Conditional budget arithmetic using the external estimates in lines 92-96.",
          "Those finite-grid and tail estimates require separate verification."]
assert 9/(4*D) < 10 and 3/D**2 < 51
assert 3 < 2*I0-A < 2*I1-1 == Q('3.62') < 4
micro = Q(1,10**6)
nano = Q(1,10**9)
near_cost = 8*17*micro/(m0*L)
assert near_cost < 1
assert (160+2*25)/L < 2400
j_bound = 2+25*(3-A)+160*(2*I1-4)
assert j_bound < 141
pe = nano*(2400+3*(10*160+51*141))
assert pe < 30*micro
budget = (170+12+30+54)*micro
far_cost = 32*budget/(m*D)
assert far_cost < 1
show("conditional near cost fraction",near_cost)
show("conditional BPe norm bound restricted to [A,infinity)",pe)
show("conditional BV norm bound",budget)
show("conditional far cost fraction",far_cost)
lines.append("PASS for the checks in this script.")
report = "\n".join(lines)+"\n"
if sys.argv[1:] == ["--save"]:
    here.with_suffix(".txt").write_bytes(report.encode("ascii"))
elif sys.argv[1:]:
    raise SystemExit("Expected no arguments or --save.")
print(report,end="")
