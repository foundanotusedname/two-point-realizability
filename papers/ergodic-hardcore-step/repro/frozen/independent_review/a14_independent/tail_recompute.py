"""Independent tail certificate. Python 3.9+, standard library only.
Run py -3 -B independent_review/a14_independent/tail_recompute.py
Only mixA14.json from the pinned archive supplies numerical data.
"""
import json
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial, prod, ceil
from pathlib import Path
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Keep assertions on.")
folder = Path(__file__).resolve().parent
archive = folder.parents[1] / "TwoPoint_A" / "A14-review.zip"
with ZipFile(archive) as z:
    raw = z.read("TwoPoint_A/experiments/mixA14.json")
digest = sha256(raw).hexdigest()
assert digest == "ca14fa9d79e22d224fbb172b094f038337528596ae89a2be5596dcc45286bb54"

# Machin: 4 atan(1/5)-atan(1/239)=pi/4. Even length gives a lower bound.
def atan(n, terms):
    return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(terms))

P = 10**45
lower = 16*atan(5, 42)-4*atan(239, 13)
upper = 16*atan(5, 43)-4*atan(239, 12)
p0 = int(lower*P)
assert p0 == int(upper*P) and lower > F(314,100)
h = F(p0-P,44*P)
D = 5*h
beta, lam = F(9,4)/D, 3/D**2
theta_max = F(5,10**11)   # check applies to the whole interval 0 <= theta <= theta_max
rows = json.loads(raw)
w = Counter()
for i,j,p,v,*rest in rows:
    assert 2 <= i <= 38 and (j == -1 and i >= 5 or 0 <= j and 2*(j+1) <= i)
    assert min(p,v) >= 0 and len(rest) == 16
    w[i,j] += p+v
W = sum(w.values())
assert len(rows) == len(w) == 274 and W == 10000000009549612
imax = max(i for i,j in w)
js = sorted({j for i,j in w})
assert 13*upper < 520 and 1+(imax+6)*h < upper < 4

# The coefficients in d are in the falling-factorial basis.
# Determine them by applying the sixth-order operator to all a**x, x = 0,...,6.
# Row test polynomial: prod(1+m+x+q) for q=0..5.
# Bessel test polynomial: prod(x-m-p-1-2q) for q=0..5.
def expand(poly):
    c = []
    for d in range(7):
        value = poly(d) - sum(c[t]*comb(d,t)*factorial(t) for t in range(d))
        assert value % factorial(d) == 0
        c.append(value//factorial(d))
    return c

def row_coeff(m):
    return expand(lambda x: prod(1+m+x+q for q in range(6)))

def cross_coeff(m,p):
    return expand(lambda x: prod(x-m-p-1-2*q for q in range(6)))

# Direct signed binomial convolution. Keep signs until after merging for the marginal.
def offsets(i,d):
    return [sum((-1)**b*comb(d,b)*w[i-b,j] for b in range(d+1)) for j in js]

M = {}
N = {}
for d in range(7):
    for i in range(imax+d+1):
        groups = offsets(i,d)
        M[i,d] = F(sum(map(abs,groups)), W)/h**d
        N[i,d] = F(abs(sum(groups)), W)/h**d
    assert sum(N[i,d] for i in range(imax+d+1)) <= 2**d/h**d

def row_bound(m):
    values = []
    for d,c in enumerate(row_coeff(m)):
        power = 5+m+d
        subtotal = sum(M[i,d]*(1+h*(i+6-d))**power for i in range(imax+d+1))
        transfer = 2*theta_max*(2/h)**d*(1+40*h)**power
        values.append(abs(c)*(subtotal+transfer))
    return sum(values)

def cross_bound(m,p):
    return sum(abs(c)*N[i,d]/(1+h*i)**(6+m-d)
               for d,c in enumerate(cross_coeff(m,p)) for i in range(imax+d+1))

# Separate multipliers for m=0 (density), 1 (primitive) and 2 (second primitive).
S = [row_bound(m) for m in range(3)]
T = [cross_bound(m,p) for m,p in [(0,0),(1,1),(2,0)]]
weights = [1,beta,lam]
scale = 10**12
def total(tau, z):
    same = [2*z(m+6)*weights[m]*S[m]/tau**(6+m)/(5*515**5) for m in range(3)]
    cross = [2*z(m+6)*weights[m]*T[m]*[1,1,F(6,5)][m]/2**(6+m)/(4*519**4)
             for m in range(3)]
    return [same, cross]

def zeta_upper(k):
    return sum(F(1,i**k) for i in range(1,11)) + F(1,(k-1)*10**(k-1))

assert zeta_upper(6) < F(21,20)
def up(x):
    return ceil(scale*x)
out = [
    "mixA14 sha256 = "+digest,
    f"W = {W}, records = {len(rows)}, p0 = {p0}",
    "conditional on 0 <= theta <= 5e-11",
    "row coefficients = "+str([row_coeff(m) for m in range(3)]),
    "cross coefficients = "+str([cross_coeff(m,p) for m,p in [(0,0),(1,1),(2,0)]]),
    "ceil S(0,1,2) = "+str(list(map(ceil,S))),
    "ceil T(00,11,20) = "+str(list(map(ceil,T))),
    "The following values are exact upward roundings in units of 1e-12."
]
for title,tau,z in [
    ("A14 constants", F(6), lambda k: F(21,20)),
    ("2*pi > 6.28 and separate zeta(6+m) integral tests", F(628,100), zeta_upper)
]:
    same,cross = total(tau,z)
    out.extend([
        title,
        "  row contributions    "+str(list(map(up,same)))+"  sum "+str(up(sum(same))),
        "  across contributions "+str(list(map(up,cross)))+"  sum "+str(up(sum(cross))),
        "  combined "+str(up(sum(same)+sum(cross))),
    ])
    assert sum(same)+sum(cross) < F(54,10**6)
report = "\n".join(out)+"\n"
print(report,end="")
(folder / "tail_values.txt").write_text(report,encoding="utf-8")
