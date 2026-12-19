"""Independent finite stress tests for A16 and A17. Python 3 standard library.
These checks do not prove the infinite graph construction or ergodicity.
Run from the project root with py -3 -B independent_review/ergodic_a16_a17_checks.py.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def require(ok, description):
    if not ok:
        raise ArithmeticError(description)
    print("PASS", description)


def rivals():
    # The candidate of a third centre affects the two rival coins.
    # Enumerate the entire proposal graph, not just the designated edge.
    answer = {}
    race = (F(1, 4), F(3, 4))
    a = (F(1, 30), F(1, 5))
    b = (F(1, 20), F(1, 8))
    common = sum(w*(1-x)*(1-y) for w, x, y in zip(race, a, b))
    split = prod(sum(w*(1-x) for w, x in zip(race, t)) for t in (a, b))
    require(common != split and common > F(1, 2), "P3 rival events are dependent")
    for target in (F(1, 100), F(-1, 80), F(0)):
        q = 8*abs(target)
        sign = (target > 0) - (target < 0)
        for label, denom in (("joint", common), ("marginal", split)):
            cell = {(i,j): F(0) for i,j in product((1,-1), repeat=2)}
            for w, x, y in zip(race, a, b):
                for ij, ik, jk in product((False, True), repeat=3):
                    weight = w*prod(p if event else 1-p for p,event in
                                      ((q,ij),(x,ik),(y,jk)))
                    corr = F(sign, 2)/denom if ij and not (ik or jk) else F(0)
                    # A solitary rival does not correlate the two designated ends.
                    for i,j in cell:
                        cell[i,j] += weight*(1+i*j*corr)/4
            require(sum(cell.values()) == 1 and min(cell.values()) >= 0 and
                    cell[1,1]+cell[1,-1] == cell[1,1]+cell[-1,1] == F(1,2),
                    "P3 fair marginals, %s, b=%s" % (label,target))
            answer[label] = [v-F(1,4) for v in cell.values()]
        want = [target,-target,-target,target]
        require(answer["joint"] == want, "P3 four signed masses, b=%s" % target)
        if target:
            require(answer["marginal"] != want, "wrong isolation product detected")


def fixed_count():
    # Finite analogue of F. The supports of its optimizing subsets need
    # not agree for different tests. Check both the objective and the count.
    ps = [F(k,20) for k in (5,9,11,14,18)]
    k, n = 3, len(ps)
    ps = [p+(k-sum(ps))/n for p in ps]
    gamma = min(min(p,1-p) for p in ps)
    sets = list(combinations(range(n), k))
    for f in product((-1,0,1),repeat=n):
        shift = [gamma*sum((x>y)-(x<y) for y in f)/n for x in f]
        pp = [p+s for p,s in zip(ps,shift)]
        gain = gamma*sum(abs(x-y) for x in f for y in f)/(2*n)
        if not (sum(pp) == k and min(pp) >= 0 and max(pp) <= 1 and
                sum(x*s for x,s in zip(f,shift)) == gain and
                max(sum(f[j] for j in a) for a in sets) >= sum(x*p for x,p in zip(f,pp))):
            raise ArithmeticError(f)
    require(True, "F fixed count and support comparison for 243 test vectors")


def seam():
    # Conditional on the mask geometry, the two counts share a centred current.
    # Averaging their intensities separately would discard a genuine covariance.
    slope, v, u = F(1,203), F(7,22), F(6,19)
    outcomes = [(F(2,3),-1), (F(1,3),2)]
    pair = sum(p*(v+slope*j)*(u-slope*j) for p,j in outcomes)
    require(pair == v*u-2*slope**2 and pair != v*u, "S5 shared-current covariance")
    # Uniform upper and lower allowances on the strips, valid throughout R17.
    amin = (1-2*F(1,500))/3
    require(F(".32")/amin == F(80,83) < 1 and F(".31")>F(".2"),
            "S4 strip bound including two adjacent edges")


def iteration():
    # t_n is geometric, so the unexamined tail from n+1 on sums to t_n.
    keep = F(1)
    for j in range(1,81):
        t = F(1,2**(j+10))
        keep *= 1-t
        if keep*(1-t) < F(1023,1024):
            raise ArithmeticError("retention bound")
        if 5*t+5*sum((F(1,2**(i+10)) for i in range(j+1,81)), F(0))+5*F(1,2**90) != 10*t:
            raise ArithmeticError("old tests")
    require(True, "E17 retained centres and old variance tests including infinite tail")
    # Exact coefficient in units of beta, with adjacent targets t and t/2.
    require(F(1,8)+F(1,16)+F(1,32)+F(1,16) == F(9,32) < 1,
            "E17 correction target remains inside R17")
    overlap = 2*(1-F(3,86))**2-1
    require(overlap>F(".8") and F(".8")*(F(1,2*10**95))**2*F(".31")**2
            == F(1922,10**195) > F(1,10**194), "P1 centre-pair lower bound")
    require(16*130*10**194*F(2,10**220)==F(416,10**25)<F(1,2),
            "P3 uniform conflict bound")


if __name__ == "__main__":
    rivals()
    fixed_count()
    seam()
    iteration()
