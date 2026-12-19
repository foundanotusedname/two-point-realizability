"""Exact checks at the corner and for a shared-vertex rounding example.
The continuous estimates and the ergodic argument are in the proof files.
"""
from fractions import Fraction as F
from itertools import product, permutations

def corners():
    # Vertices of p10+p11<=u, p01+p11<=u, p>=0.
    # At fixed p11 the remaining two variables vary in a rectangle.
    u = F(1, 500)
    values = []
    for both in (0, u):
        for a,b in product((0,u-both), repeat=2):
            mass = {(True,True):1-both-a-b, (False,True):a,
                    (True,False):b, (False,False):both}
            survive = F(0)
            for (i,j),prob in mass.items():
                for x,y,z in permutations(range(3)):
                    survive += prob * F(int(i and j and x>y and x>z),6)
            values.append(survive)
    worst = min(values)
    assert worst == F(83,250)
    assert 1/(F("3.14")*worst)<1
    assert F("1.08")*F("1.733")*F("1.03")**2 < 2
    print("min priority survival",worst,"max strip intensity <",1/(F("3.14")*worst))

def rounding():
    # Two disjoint edges have no conditional covariance from vertical rounding.
    # Consecutive edges sharing a vertex should have nonzero covariance.
    u = [F(j,13) for j in (1,4,8,3,11,7)]
    base = [3,-1,0,2,1,-2]
    flow = [base[i]+u[(i+1)%6]-u[i] for i in range(6)]
    mean = [F(0)]*6
    cov = [F(0)]*6
    total = F(0)
    for bits in product([0,1],repeat=6):
        mass = F(1)
        for bit,t in zip(bits,u):
            mass *= t if bit else 1-t
        total += mass
        errors = [bit-t for bit,t in zip(bits,u)]
        shifts = [errors[(i+1)%6]-errors[i] for i in range(6)]
        new = [a+b for a,b in zip(flow,shifts)]
        assert sum(new)==sum(flow)
        assert all(x.denominator==1 for x in new)
        for i in range(6):
            mean[i] += mass*new[i]
            cov[i] += mass*shifts[0]*shifts[i]
    assert total==1 and mean==flow
    assert cov[1]==-u[1]*(1-u[1]) and cov[5]==-u[0]*(1-u[0])
    assert cov[2:5]==[0,0,0]
    print("64 vertex outcomes, shared covariance",cov[1],"disjoint covariances zero")

if __name__=="__main__":
    corners()
    rounding()
