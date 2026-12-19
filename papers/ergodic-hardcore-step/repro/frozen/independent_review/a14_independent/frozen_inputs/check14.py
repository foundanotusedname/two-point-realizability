from row14 import *
from bound14 import tailbound
def ceil(x):return -((-x.numerator)//x.denominator)
def polys5():
    def bern(t,j):
        out=[]
        for l in range(5):
            a=[1];den=1
            for i in range(5):
                if i!=l:
                    a=[(j-i)*b+d for b,d in zip(a+[0],[0]+a)]
                    den*=l-i
            out.append(sum(a[k]*comb(t,k)*(12//comb(4,k)) for k in range(t+1))*(24//den))
        return out
    return [[bern(t,j) for t in range(5)] for j in range(4)]
P5=polys5()
def oninterval(a,t):
    j=min(max(0,t-2),len(a)-5)
    b=a[j:j+5]
    return max(abs(sum(x*y for x,y in zip(c,b))) for c in P5[t-j])//288+1
def results(grid,R,X):
    B=10**12
    assert len(R)==len(X)==47509 and len(grid)==519
    assert grid[0][:2]==(1,491) or grid[0][:2]==[1,491]
    out=[]
    for n,d,rem,j in grid:
        e=[];y=[];u=[];v=[]
        for t in range(d+1):
            r=Fr(n*d+t,d)
            x0,x1,x2=X[j+t];z0,z1,z2=R[j+t]
            f0=r-Fr(x0+z0,Q)
            f1=(r**2-1)/2-Fr(x1+z1,Q)
            f2=(r**3-3*r+2)/6-Fr(x2+z2,Q)
            e.append(int(f0*B))
            y.append(int((f0+c1*f1+c2*f2)*B))
            u.append(f1);v.append(f2)
        # G,C1,C2 errors 1e-14, 2e-17, 2e-17 at each k.
        # The last 1e-14 also covers other fixed-point truncations.
        b=n+1
        allowance=3*(2+ceil(Fr(b,100)+Fr(b*b,5000)+Fr(51*b**3,50000)))
        vals=[oninterval(y,t)+rem+allowance for t in range(d)]
        if n==1:
            ev=[oninterval(e,t)+rem+allowance for t in range(215)]
            print('short x 1e12',max(ev),sum(ev)//d+1,ceil(abs(u[215])*B),ceil(abs(v[215])*B))
            print('H sup, J sup at nodes',max(ceil(abs(a)*B) for a in u[:216]),max(ceil(abs(a)*B) for a in v[:216]))
            assert max(ev)<=16900000
            assert abs(u[215])*B<24800 and abs(v[215])*B<1800
            assert max(map(abs,u[:216]))*B<132000
            vals=vals[215:]
        out.append(max(vals))
    print('first 18 x 1e12',out[:18])
    print('sums through 520 x 1e12', [sum(out[i:j]) for i,j in [(0,3),(3,15),(15,35),(35,110),(110,175),(175,300),(300,CUT)]],sum(out))
    print('infinite tail x1e12',tailbound())
    assert sum(out)<170000000
    # units 10^(-9) for the following short-range displacement.
    assert 132+Fr(17000,2*491)+1<160
    assert Fr(222,100)*2-Fr(706,491)>3
    assert Fr(2*25+160,1)/Fr(9,100)<2400
    assert 2+25*(3-Fr(706,491))+Fr(62,100)*160<141
    assert 2400+3*(10*160+51*141)<30000
    assert 8*Fr(17,10**6)<Fr(9,1000)*Fr(9,100)
    assert 32*Fr(170+12+30+54,10**6)<Fr(39,1000)*D0
    print('Total certified <= 266e-6, required > 292e-6. Short and long budgets passed.')
if __name__=='__main__':
    grid,R=json.loads(path.with_name('row14cache.json').read_text())
    X=json.loads(path.with_name('xt14cache.json').read_text())
    results(grid,R,X)
