"""Rational margins used in TABLE_A14. Independent of the radius loop."""
from grid14 import *
from check14 import P5
def bern(a):
    p=len(a)-1
    return [sum(a[j]*Fr(comb(k,j),comb(p,j)) for j in range(k+1)) for k in range(p+1)]
def check():
    assert H6<3200000*W and H5[5]<520000*W
    assert all(H5[l]/Fr(W)<520000 for l in range(6))
    assert 2*720*Fr(100,29)**7<9000000
    assert 2*3200000*260+9000000<1700000000
    # Six-node interpolation and coefficient integrals
    for j in range(6):
        a=[sum(x*(l-3)**j for l,x in enumerate(row)) for row in CP]
        assert a==[120*(-1)**j*(i==j) for i in range(6)]
        for t in range(8):
            u=[(x**j,0,0) for x in range(-2,4)]
            assert six(u,2,t,7)[0]==120*t**j*7**(5-j)
    for j in range(4):
        for l in range(5):
            u=[sum(x*i**l for i,x in enumerate(row)) for row in P5[j]]
            assert u==[288*y for y in bern([comb(l,k)*j**(l-k) if k<=l else 0 for k in range(5)])]
    # Lebesgue bounds, split into unit or quarter intervals
    basis=[[Fr(x,120) for x in column] for column in zip(*CP)]
    for q in range(4):
        v=[bern([x/4**i for i,x in enumerate(shift(poly,Fr(q,4)))]) for poly in basis]
        assert max(sum(abs(x) for x in b) for b in zip(*v))<3
    for j in range(4):
        v=[list(map(lambda y:Fr(y,288),col)) for col in zip(*P5[j])]
        for q in range(4):
            w=[]
            for k,poly in enumerate(v):
                a=[Fr(0)]*5
                for t,b in enumerate(poly):
                    for u in range(5-t):
                        a[t+u]+=b*comb(4,t)*comb(4-t,u)*(-1)**u
                w.append(bern([x/4**i for i,x in enumerate(shift(a,Fr(q,4)))]))
            assert max(sum(abs(x) for x in b) for b in zip(*w))<3
    for j in Z:
        for t in range(0,44,2):
            y=bpiece(j,5,t)
            a=[q*Fr(6,2*min(j+1,6))*2**k for k,q in enumerate(y)]
            u=bern(a)
            assert min(u)>=0 and max(u)<=3
            assert max(abs(z-v)*Fr(5,2) for z,v in zip(u,u[1:]))<=15
    eps=Fr(1,K)
    assert Fr(9,600)*1700000000*eps**5 < Fr(1,10**15)
    assert Fr(45,600)*1700000000*eps**6 < Fr(11,10**20)
    assert Fr(9,720)*9000000*eps**6<Fr(1,10**21)
    assert Fr(9,720)*10**12*eps**6<Fr(11,10**18)
    assert 6*Fr(1,160)**13*220 < Fr(1,10**24)
    # small t: G'/t and derivatives via integrating G''(st)
    for top,bot in ((Fr(20,100),Fr(5,1000)),(Fr(4,5),Fr(20,100))):
        H=[2*fac(j+2)/(Fr(109,100)-top)**(j+3) for j in range(5)]
        assert H[4]<10**12
        assert sum(comb(3,j)*H[j]*fac(3-j)/bot**(4-j) for j in range(4))<10**12
    assert Fr(JMIN,K)>Fr(48,10000) and Fr(PI,P*CUT)-3*eps>Fr(5,1000)
    # high t, bound for order six
    a=b=Fr(8)
    for k in range(1,7):
        a,b=((abs(2-k)*a+300000000)*Fr(100,79),(abs(3-k)*b+a)*Fr(100,79))
    assert max(a,b)<10**12
    assert 2*260*520000<300000000
    assert 3*Fr(2,10**18)+Fr(11,10**18)+Fr(1,10**20)<Fr(2,10**17)
    assert K==32768 and CUT==520 and Q==10**27
    print('Table, spline, Bernstein and analytic margin checks passed.')
if __name__=='__main__':check()
