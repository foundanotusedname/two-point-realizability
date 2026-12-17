"""Exact finite checks for planar charge cancellation and calibrated rounding."""
from fractions import Fraction as F
from itertools import product


def rounding():
    checked = 0
    for t, var in product((F(i, 37) for i in range(37)), (F(1), F(5, 2), F(15))):
        k = 4
        p = (var - t * (1 - t)) / (k * (k + 1))
        assert 0 <= p <= 1
        law = []
        for gap, weight in ((0, 1-p), (k, p)):
            a, b = gap + t, gap + 1 - t
            law.extend([(-a, weight*b/(a+b)), (b, weight*a/(a+b))])
        assert sum(w for x, w in law) == 1
        assert all((x+t).denominator == 1 and abs(x) <= k+1 for x, w in law)
        assert sum(w*x for x, w in law) == 0
        assert sum(w*x*x for x, w in law) == var
        checked += 1
    print("planar rounding laws", checked)


def cancellation():
    checked = 0
    for a, b in product(range(80, 91), range(47, 54)):
        points = [(0, 0), (100, 0), (-b, a), (-b, -a)]
        q = [1, -F(b, 100+b), -F(50, 100+b), -F(50, 100+b)]
        assert sum(q) == 0
        for i in (0, 1):
            assert sum(c*p[i] for c, p in zip(q, points)) == 0
        by_dist = {}
        for i, j in product(range(4), repeat=2):
            d2 = sum((x-y)**2 for x, y in zip(points[i], points[j]))
            by_dist[d2] = by_dist.get(d2, 0) + q[i]*q[j]*d2
        total = 0
        for d2 in sorted(by_dist):
            total += by_dist[d2]
            assert total <= 0
        assert total == 0
        checked += 1
    print("ordered squared-distance cutoff checks", checked)


if __name__ == "__main__":
    rounding()
    cancellation()
    print("OK")
