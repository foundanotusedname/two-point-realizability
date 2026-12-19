"""Independent rational checks. Run python -B base_independent.py. No imports from TwoPoint_A."""
from pathlib import Path
from fractions import Fraction as F
from math import comb, factorial as fac, isqrt
from functools import lru_cache
from collections import defaultdict
import json

if not __debug__:
    raise ValueError("enable assertions")


def upper(x):
    return -((-x)//1)


def dec(x, power):
    return x*10**power//1


def convolution(a, b):
    # (k,-1) denotes the point mass at k. Higher indices are truncated factorial powers.
    out = defaultdict(F)
    for (k, i), x in a.items():
        for (m, j), y in b.items():
            out[k+m, i+j+1] += x*y
    return out


def tv_bound(a, div=8):
    """Sum of upper bounds obtained from Cauchy-Schwarz on equal-length cells."""
    n = max(j for k, j in a)
    end = max(k for k, j in a)
    scale = 10**18
    value = 0
    for w in range(end+1):
        coeff = [sum(x*F((w-k)**(j-l), fac(l)*fac(j-l))
                     for (k, j), x in a.items() if w >= k and j >= l)
                 for l in range(n+1)]
        if w == end:
            assert not any(coeff)
            break
        integrated = [F(0)]*(2*n+2)
        for i, x in enumerate(coeff):
            for j, y in enumerate(coeff):
                integrated[i+j+1] += x*y/(i+j+1)
        prev = 0
        for i in range(1, div+1):
            endval = sum(x*F(i, div)**l for l, x in enumerate(integrated))
            value += 1+isqrt((endval-prev)*scale**2//div)
            prev = endval
    return F(value, scale)


def check_inverse():
    k = {(0, -1): 1, (0, 0): F(-3, 2), (1, 0): 2, (2, 0): F(-1, 2)}
    b = {(0, -1): 1, (0, 0): F(9, 4), (0, 1): 3}
    r = convolution(k, b)
    assert r.pop((0, -1)) == 1
    t = defaultdict(F)
    term = r
    for j in range(1, 9):
        for key, value in term.items():
            t[key] += (-1)**j*value
        term = convolution(r, term)
    u, v = tv_bound(t), tv_bound(term)
    assert u + 2*v < 1 and 2*v < 1
    print("A13 Cauchy-Schwarz TV upper bounds T,R^9,M x 10^8",
          *[upper(i*10**8) for i in (u, v, (1+u)/(1-v))])


def atan_sum(q, n=100):
    return sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))


# pi/4 = atan(1/2)+atan(1/3)
pi_lo, pi_hi = [4*(atan_sum(2, n)+atan_sum(3, n)) for n in (100, 101)]
assert dec(pi_lo, 45) == dec(pi_hi, 45)
h = (F(dec(pi_lo, 45), 10**45)-1)/44
D = 5*h
assert (1+44*h)*(1+F(1, 10**220)) < pi_lo
assert pi_lo - 1 - 44*h > F(1, 10**47)

# Telescope 1/(2(n-1/2)^2) - 1/(2(n+1/2)^2).
nmax = 4096
scale = 10**33
part = F(sum(scale//(n**3) for n in range(1, nmax+1)), scale)
over = F(2, (2*nmax+1)**2)
zeta_lo = part + over*(1-F(1, 4*(nmax+1)**2))**2
zeta_hi = part + F(nmax, scale) + over

mom = [F(1)] + [F(0)]*34
for _ in range(6):
    mom = [sum(comb(k, i)*mom[k-i]*F(1, (i+1)*2**i)
               for i in range(0, k+1, 2)) for k in range(len(mom))]


@lru_cache(None)
def inverse_moment(i, p):
    center = 1+(i+3)*h
    assert 3*h/center < F(1, 8)
    terms = [comb(p+k-1, k)*mom[k]*(h/center)**k/center**p for k in range(0, 35, 2)]
    # For p=1 or 3, adjacent even terms have ratio <= 6*(3*h/center)^2 < 1/8.
    lower = sum(terms[:-1])
    return lower, lower + F(8, 7)*terms[-1]


def drift(i, j):
    ea = 1+(i+3)*h
    if j < 0:
        const, multiplier = 0, D**2/3
    else:
        # Dirichlet(1,...,1) linear functional on the seven normalized spline knots.
        knots = [1+2*h*max(0, t-5) for t in range(j, j+7)]
        ez = sum(knots)/7
        ez2 = (sum(knots)**2+sum(x*x for x in knots))/56
        const, multiplier = ea-2*ez, ez2
    return tuple(F(1, 3)-ea/12-(const+multiplier*inverse_moment(i, 1)[s]
                                 +zeta*inverse_moment(i, 3)[s])/4
                 for s, zeta in ((1, zeta_hi), (0, zeta_lo)))


def check_table():
    table = Path(__file__).resolve().parents[2]/"TwoPoint_A"/"experiments"/"mixA14.json"
    rows = json.loads(table.read_text(encoding="utf-8"))
    weights = {(i, j): (r, w) for i, j, r, w, *_ in rows}
    total = sum(r+w for r, w in weights.values())
    assert len(rows) == len(weights) == 274 and total == 10000000009549612
    low = high = 0
    for i, j, r, w, *parts in rows:
        assert min(r, w, *parts[:4]) >= 0
        assert sum(parts[:4]) + 2*sum(map(abs, parts[4:])) <= w
        assert 2 <= i <= 38 and (j == -1 and i >= 5 or 0 <= j and 2*(j+1) <= i)
        a, b = drift(i, j)
        low += (r+w)*(a*scale//1)
        high += (r+w)*upper(b*scale)
    lower, higher = F(low, total*scale), F(high, total*scale)
    d0, d1 = drift(34, -1)
    d2, d3 = drift(34, 0)
    assert 8 < lower*10**12 <= higher*10**12 < 9
    assert F(1, 5) < d0-d3 <= d1-d2 < 10
    for name, a, b in (("gamma", lower, higher), ("Delta", d0-d3, d1-d2),
                       ("theta", lower/(d1-d2), higher/(d0-d3))):
        print(name, "x 10^18 enclosed by", dec(a, 18), upper(b*10**18))
    assert higher/(d0-d3) < F(5, 10**11)
    near = min(F(weights[i, j][0], total)*6/(h**2*2*min(6, j+1))
               for i in range(20, 27) for j in range(10))
    far = min((F(weights[i, -1][0], total)-F(5, 10**11))/(h*D)
              for i in range(5, 37))*F(87, 100)
    assert near >= F(".009") and far >= F(".039063")
    print("near/far lower densities x 10^9", dec(near, 9), dec(far, 9))


def check_margins():
    P, stars = F(1, 10**100), F(1, 10**95)
    eps, eta = F(1, 10**180), F(1, 10**220)
    assert 500*(3*P+stars) < F(".000063")
    # Geometry and mass for the oblique rows in T5
    assert F(".1")*F(".99")*F(".5")/pi_hi-F(".001") > F(".01")
    assert F(".06")**5*F("12.5")/F(".03") >= F(".0001")
    assert F(".1")*F(".01")*F(".06")*F(".0001") > F(1, 10**10)
    assert 2*1000*F(".1")*2*100 < 10**7
    assert F(1, 10**10)-F(10**7, 10**20) > F(1, 2*10**10)
    assert (1+10**20)*2*10**10 < 10**33
    assert (5*2+2*F(".4"))*10**18*10**10 < 10**32
    assert 2*10**33*eps < P/160
    assert 4*10**19*4*4 < 10**22
    # Localized shift for K on R/piZ
    assert F("1.56") < pi_lo/(F("2.001")*(1+eta))
    assert pi_hi/(F("1.999")*(1-eta)) < F("1.58")
    assert F("1.56")/(F("1.58")**2 + F(".181")**2) > F(".60")
    assert 1/F("1.56") < F(".65")
    assert F(".5")*F(".002")**2*F(".0001")/F("2.1")*F(".02") > F(1, 10**14)
    assert 8*10**21*10**26*eps/P < 1
    # R3 from integration by parts
    same = F(4*14**6*4**11*10**12, 3**6)
    cross = 4*14**6*10**12
    assert (same/10+cross/F(".99")**5)/F(".99") < 10**26
    assert 10**30*eta+2*P*10**30+stars*10**32+(10**26+10**57)*eps < F(1, 10**60)
    assert F(17, 10**6)+F(1, 10**28) < F(".009")*F(".09")/8
    assert F(266, 10**6)+F(62*201, 10**28) < F(".039")*D/32
    print("A17 R1 and center budget checks passed")
    print("far budget floor x 10^12", dec(F(".039")*D/32, 12))


if __name__ == "__main__":
    check_inverse()
    check_table()
    check_margins()
