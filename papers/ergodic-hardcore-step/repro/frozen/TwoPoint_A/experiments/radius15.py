"""Exact scalar checks for RADIUS_A15.md. No numerical integration."""
from fractions import Fraction as F


def atan_bounds(q):
    x = F(1, q)
    lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(40))
    return lo, lo+x**81/81


def main():
    l, u = atan_bounds(5)
    r, s = atan_bounds(239)
    lower, upper = 16*l-4*s, 16*u-4*r
    scale = 10**45
    top = lower*scale//1
    assert top == upper*scale//1
    assert lower - F(top, scale) > F(1, 10**47)
    print("floor(10^45*pi) =", top)
    print("pi - a_max > 10^-47")
    eps = F(1, 10**220)
    P = F(1, 10**100)
    assert (1+eps)*F(top, scale) < lower
    assert F("0.06")**5 / F(".03") * F("12.5") >= F(1, 10**4)
    assert 3*P*500 < F(".000063")
    assert F(".1")*F(".01")*F(".06")*F(".0001") > F(1, 10**10)
    assert 2*10**33*eps < P/160
    assert 8*10**21*10**26*eps/P < 1
    assert F(".5")*F(".002")**2*F(".0001")/F("2.1")*F(".02") > F(1, 10**14)
    assert 10**30*eps+2*P*10**30+10**26*eps+10**57*eps < F(1, 10**60)
    D = 5*F(top-scale,44*scale)
    assert F(17,10**6)+F(1,10**28) < F(".009")*F(".09")/8
    assert F(266,10**6)+F(62*201,10**28) < F(".039")*D/32
    print("scalar budget checks passed for epsilon = 10^-220")


if __name__ == "__main__":
    main()
