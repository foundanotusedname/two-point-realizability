"""Independent rational checks of selected estimates in TwoPoint_A/*_A15.md.
All transcendental inputs are bounded using 3.14 < pi < 22/7 or rational series bounds.
Run with py -3 -B independent_review/a15_bounds_review.py. No files are written.
"""
from fractions import Fraction as F
from itertools import product


def check(label, condition):
    if not condition:
        raise ValueError(label)
    print("PASS", label)


def proposal_check():
    # Two vertices A,B in separate rows and a third in a third row.
    # A shared hidden jitter of C affects both competing proposal coins.
    # Treat all probabilities as rational. Check both signs, including zero.
    weights = [F(2, 7), F(5, 7)]
    rivals = [(F(1, 11), F(2, 13)), (F(1, 5), F(1, 6))]
    survival = sum(w*(1-a)*(1-b) for w, (a,b) in zip(weights, rivals))
    marg = [sum(w*(1-r[j]) for w,r in zip(weights,rivals)) for j in (0,1)]
    check("joint survival differs from product of marginals", F(1,2) < survival != marg[0]*marg[1])
    P = F(1, 17)
    for B in (F(1, 20000), -F(1, 31000), F(0)):
        q = 4*abs(B)/P
        corr = F((B > 0)-(B < 0), 2)/survival
        masses = [F(0)]*3
        for weight,(a,b) in zip(weights,rivals):
            for edge,ac,bc in product((0,1),repeat=3):
                prob = weight*(q if edge else 1-q)*(a if ac else 1-a)*(b if bc else 1-b)
                v = corr if edge and not ac and not bc else 0
                for i,j in product((-1,1),repeat=2):
                    masses[1+(j-i)//2] += prob*(1+i*j*v)/4
        if [P*(m-o) for m,o in zip(masses,(F(1,4),F(1,2),F(1,4)))] != [-B/2,B,-B/2]:
            raise ValueError("conditional compensation")
    check("compensated central and two side masses, all signs", True)


def bounds():
    lo, hi = F("3.14"), F(22,7)
    eps, P = F(1,10**220), F(1,10**100)
    a0, a1 = F("1.9"), F("2.1")
    s0,s1 = F("1.4"),F("1.7")
    check("row separation", s0 < lo/(F("1.01")*a1) < hi/(F(".99")*a0) < s1)
    check("uniform bump upper and interior lower", 1/(F(".03")*F(".08")) <= 500 and
          F(".06")**5/(F(".03")*F(".08")) >= F(".0001") and
          F(".06")/6+5*F(".0009") < F(".015"))
    # Number of permissible integers per r, including rounding loss for r>1000.
    check("interior lattice count and all-angle upper count",
          F(".1")*F(".99")/(2*hi)-F(".001") > F(".01") and
          2*F(".75")/s0 < 2)
    check("sector probability and W lower bound", F(".5")/hi > F(".1") and
          F(".1")*F(".01")*F(".06")*F(".0001") > F(1,10**10))
    # Singular integral: sum_{j != 0} |j|^-2 = pi^2/3.
    t6 = 2 + 2*hi**3/3 + 3
    cond = 2*1000*2*F(".1")*t6
    wmin = F(1,10**10)
    wg = wmin/2
    check("T6 split, multiplicities, good weight", s0/F(".75")>1 and
          t6<100 and cond<10**7 and wmin-cond/10**20>wg)
    marginal = F(2000)/wg
    smoothing = marginal/F(".1")
    b1 = (1+10**20)/wg
    b2 = (5*2 + F(".4")*2)*smoothing/wmin
    check("T3 simultaneous proposal bounds", marginal<10**17 and smoothing<10**18 and
          b1<10**33 and b2<10**32 and max(b1,b2)*2*eps < P/160)
    kernel = marginal*4*F("1.2")**2/F(".1")
    # Use r/r^2 <= 1/j, (j+1)^2 <= 4 j^2 and sum_{j<=1.2r} j <= 4(1+r^2).
    check("T2 shell sum and F", kernel < 10**19 and 4*4*4*kernel<10**22 and
          hi*(2*10**22+2001**4)<10**26)
    # Fixed a law in the explicit radius proof.
    check("Q, J far and compact estimates", 2*4*14**6*4**11*10**12*8 < 10**29*3**6
          and 2*15*100*10*100<10**29)
    # zeta(k) <= 1+1/(k-1) < 2 for k=5,6.
    deriv = F(2*4*14**6*10**12*2,2**6)*(F(10,9)+2)
    check("cross-row radial derivative and weighted sum", deriv < 10**22 and
          8*deriv/F(".9")**5<10**30)
    smin,smax = F("1.56"),F("1.58")
    check("arc geometry", lo/((1+eps)*F("2.001"))>smin and hi/((1-eps)*F("1.999"))<smax
          and smin/(smax**2+F(".181")**2)>F(".60") and 1/smin<F(".65")
          and F(".12")*F(".65") < F(".08") and F(".18")*F(".60") > F(".10"))
    t, lam = F(".02"), F(1,10**14)
    gap = t**2/6-t**4/120
    check("uniform arc and L2 gap", F(".5")*F(".002")**2*F(".0001")/a1*t > lam and
          gap>F(1,10**5) and 1/(lam*gap)<10**19)
    inv = 1/lam + 13*10**19
    check("L-infinity inverse", 13**2>hi/t and inv < 10**21)
    f = 10**26 * eps
    w = 8*inv*f/P
    tw = 10**8*P*w
    u = 10**30*eps+2*P*10**30+f+tw
    e = (1+5*10**30)*u
    proj = 4+9*2*(F(706,491)-1)/F(".09")+16
    check("angular and two-moment budgets", w<1 and tw<10**57*eps and
          u<F(1,10**60) and e<F(1,10**28) and proj<200)
    check("A14 inverse and admissible transfer", F(266,10**6)+62*201*e < F(".039")*F(".24")/32
          and F(17,10**6)+e<F(".009")*F(".09")/8 and
          5*u<min(F(8,10**13),F(5,10**11)-F(45,10**12)))
    # All multipliers of pi/R^2. Directional second moment on the annulus is 15*pi/4.
    annulus = F(2**4-1,4)
    check("nonzero-frequency upper bound", 3+F(1,8)-annulus/3 == F(15,8) < 3)


if __name__ == "__main__":
    proposal_check()
    bounds()
