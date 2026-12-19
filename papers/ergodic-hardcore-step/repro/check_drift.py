"""Independent rational check of the A14 moment transfer. No project imports."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")
raw = (Path(__file__).resolve().parent / "frozen" / "TwoPoint_A"
       / "experiments" / "mixA14.json").read_bytes()
assert sha256(raw).hexdigest() == "ca14fa9d79e22d224fbb172b094f038337528596ae89a2be5596dcc45286bb54"
table = json.loads(raw)
W = sum(p+w for _, _, p, w, *_ in table)
assert len(table) == 274 and W == 10000000009549612
h = (F("3.141592653589793238462643383279502884197169399") - 1) / 44


def zeta3():
    """Euler--Maclaurin at N. Integrate the absolute 16th derivative as a bound."""
    N = 64
    bern = [F(1, 6), F(-1, 30), F(1, 42), F(-1, 30), F(5, 66),
            F(-691, 2730), F(7, 6), F(-3617, 510)]
    partial = sum(F(1, n**3) for n in range(1, N))
    partial += F(1, 2*N**2) + F(1, 2*N**3)
    for k, b in enumerate(bern, 1):
        term = b * F(2*k+1, 2*N**(2*k+2))
        partial += term
    return partial - abs(term), partial + abs(term)


zlo, zhi = zeta3()
# X is a sum of six independent U[-1/2,1/2] variables.
order = 40
one = [F(0) if k % 2 else F(1, (k+1)*2**k) for k in range(order+1)]
mom = [F(1)] + [F(0)]*order
for _ in range(6):
    mom = [sum(comb(k, j)*mom[j]*one[k-j] for j in range(k+1))
           for k in range(order+1)]
assert mom[:3] == [1, 0, F(1, 2)]


@lru_cache(None)
def inv(i, p):
    """Enclose E[(a_i+hX)^(-p)] by positivity of the even terms."""
    a = 1 + (i+3)*h
    r = 3*h/a
    assert 0 < r < F(1, 8) and p in (1, 3)
    s = sum(comb(k+p-1, k)*mom[k]*(h/a)**k for k in range(0, order+1, 2))
    # Use |X| <= 3. Ratio of successive majorants <= p*r < 1/2.
    k = order+2
    return s/a**p, (s+2*comb(k+p-1, k)*r**k)/a**p


def drift(i, j):
    a = 1 + (i+3)*h
    base = F(1, 3) - a/12
    if j < 0:
        coeff = (5*h)**2/3
    else:
        # A normalized quintic spline is the law of a uniform simplex
        # average of its seven knots, including repetitions.
        knots = [1 + 2*h*max(l-5, 0) for l in range(j, j+7)]
        ez = sum(knots)/7
        coeff = (sum(knots)**2 + sum(t*t for t in knots))/56
        base -= (a - 2*ez)/4
    low, high = inv(i, 1)
    l3, h3 = inv(i, 3)
    return base - (coeff*high + zhi*h3)/4, base - (coeff*low + zlo*l3)/4


# Round outward *before* accumulating to keep denominators small.
def box(bounds, digits):
    l, u = bounds
    assert l <= u
    return l*10**digits // 1, -((-u*10**digits) // 1)


s = t = 0
for i, j, p, w, *_ in table:
    assert p + w > 0
    l, u = box(drift(i, j), 32)
    s += (p+w)*l
    t += (p+w)*u

g = F(s, W*10**32), F(t, W*10**32)
a, b = drift(34, -1)
c, d = drift(34, 0)
delta = a-d, b-c
assert F(8, 10**12) < g[0] <= g[1] < F(9, 10**12)
assert F(1, 5) < delta[0] <= delta[1]
theta = g[0]/delta[1], g[1]/delta[0]
assert 0 < theta[0] <= theta[1] < F(5, 10**11)
for name, bounds in (("gamma0", g), ("Delta", delta), ("theta", theta)):
    l, u = box(bounds, 25)
    print(f"{name} * 10^25 in [{l}, {u}]")
print("Independent moment bounds passed.")
