"""Fraction tests for the reserve and the four-displacement identity in A17."""
from fractions import Fraction as F
from itertools import product

def convolution(a, b):
    n = len(a)
    return [sum(a[i]*b[(j-i)%n] for i in range(n)) for j in range(n)]

def displacement_test():
    # All 11 centre differences have positive but nonconstant mass.
    n = 11
    lam = [1+min(i,n-i) for i in range(n)]
    H = [F((0,1,-2,3,0,-1)[min(i,n-i)], 1000) for i in range(n)]
    D = {0:F(1,2), -1:F(1,4), 1:F(1,4)}
    K = [F(0)]*n
    for a,b in product(D, repeat=2):
        K[(b-a)%n] += D[a]*D[b]
    KH = convolution(K,H)
    KKH = convolution(K,KH)
    target = [z-2*k+j for z,k,j in zip(H,KH,KKH)]
    actual, wrong = [F(0)]*n, [F(0)]*n
    for u in range(n):
        for a,b,c,d in product(D, repeat=4):
            mass = lam[u]*D[a]*D[b]*D[c]*D[d]
            aa,ab,ba,bb = (u+c-a)%n, (u+d-a)%n, (u+c-b)%n, (u+d-b)%n
            for dest,norm in ((actual,lam[u]),(wrong,lam[aa])):
                v = mass*H[aa]/norm
                for x,sign in ((aa,1),(ab,-1),(ba,-1),(bb,1)):
                    dest[x] += sign*v
    assert actual == target and sum(actual)==0 and actual!=[0]*n
    assert wrong != target
    assert all(2*k-j+z == h for k,j,z,h in zip(KH,KKH,actual,H))
    print("P3 identity: all 11 displacements, 891 weighted terms")
    print("using the shifted argument in the denominator gives max error",
          max(abs(x-y) for x,y in zip(wrong,target)))

def checks():
    orig = F(1,10**220)
    eps = F(1,10**180)
    P = F(1,10**100)
    reserve = F(1,10**95)
    assert (3*P+reserve)*500 < F("0.000063")
    assert 2*10**33*eps < P/160
    assert 8*10**21*10**26*eps/P < 1
    assert 10**30*orig + 2*P*10**30 + reserve*10**32 + (10**26+10**57)*eps < F(1,10**60)
    assert F("0.32")*250/83 < 1
    assert (1-F(3,86))**2 > F("0.9")
    assert F("0.8")*(reserve/2)**2*F("0.31")**2 > F(1,10**194)
    assert 16*130*10**194*2*orig < F(1,2)
    assert F(1,8)+F(1,16)+F(1,32)+F(1,16)<1
    assert F(20)*orig+eps/16 < eps/8
    # R3: multiply the two error bounds by r^6/(b*r), r>=10.
    blo = F("0.99")
    same = F(4*14**6*4**11*10**12,3**6)/blo/10
    cross = F(4*14**6*10**12)/blo**6
    assert same+cross < 10**26
    assert F(10**26,10**36) < F(1,2)
    assert F("1.01")*(1+(F(11)/F("10.9"))**6)*10**26 < 10**28
    assert 8*10**28 + 11*12**2*F("1.01")*12*2*(10**5+10**20+1)<10**32
    print("A17 scalar budgets passed")

if __name__ == "__main__":
    checks()
    displacement_test()
