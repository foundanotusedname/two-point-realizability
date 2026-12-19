"""Enclose the independent second evaluation of all the radial cells.
Does not import any submission code. Interpolate in forward differences,
and convert to Bernstein form via endpoint derivatives and the midpoint.
"""
from independent import *
import csv
unit=10**12
S=44*P*40000
K=40000
# Independent validation of margins for the second Abel table.
def verify():
    assert F(1,21)<h and 1+2*h>F(109,100)
    assert p*K//(P*520)-2>=200 and p*K//P+3<22*K//7+5
    assert F(197,K)>F(1,256) and F(22,7)+F(12,K)<4
    assert 2*F(1,3)**141*2*S<1 and 2*F(1,2048)**19*2*S<1
    # atanh2 input is exact, with rounding on its fixed point powers.
    e=1+2*sum(2+4*j for j in range(70))
    assert e*(8+1+1)+1<300000
    # J_m absolute error in S^-1 for the rescaled divided recurrence.
    errs=[600000,4*600000+1]
    for i in range(2,6):errs.append(8*errs[-1]+16*errs[-2]+1)
    assert errs[-1]<10**11
    assert F(errs[-1]*64*21**6,60*S)<F(1,Q)
    assert max(F(max(map(abs,diff(marg,k)))*21**(k+1),W) for k in range(6))<520000
    assert F(sum(map(abs,diff(marg,6)))*21**6,W)<3200000
    # Same conservative analytic lemmas as TABLE_A14, but K, integration
    # direction and quantization differ. One-sided normalized kernel masses <=1.
    tv=1700000000
    pt=F(9*tv,600*K**5)
    tot=F(45*tv,600*K**6)
    small=F(9*9000000,720*K**6)
    tail=F(6*220*2,200**13)
    accum=F(130000**3,Q*10**35)
    cnode=2*(tot*F(100,79)+small+F(6,Q)+tail+accum)+F(1,Q)
    # Dyadic evaluation uses a floor in each nested multiply. Sensitivity
    # to a point error comes from the true functions (uniform derivatives).
    shift=10**10*(F(1,P)+F(1,K*2**108))
    gquery=pt+F(6,Q)+shift+F(1,Q)
    cquery=F(9*10**12,720*K**6)+3*cnode+shift+F(1,Q)
    assert gquery<F(1,10**14) and cquery<F(2,10**17)
    print('independent raw recurrence errors in units 1/S',errs)
    print('upper bounds times 1e21, G, C on table, C on query',*[ceil(x*10**21) for x in (gquery,cnode,cquery)])
    # All interpolation error allowances are added after the polynomial bound.
    for b in range(2,521):
        assert 1+10**12*(b*(gquery+(10*b+51*b*b)*cquery)+62*F(b+1,Q)) < allowance(b)
    print('all 519 query allowances verified')
def allowance(b):
    return 2+ceil(F(50*b+b*b+F(51,10)*b**3,5000))
def cell(values,t):
    start=max(0,min(t-2,len(values)-5))
    a,b,c,d,e=values[start:start+5]
    z=t-start
    # 24 times the interpolating polynomial's coefficients.
    u=b-a
    v=c-2*b+a
    w=d-3*c+3*b-a
    q=e-4*d+6*c-4*b+a
    A,B,C,D,E=24*a,24*u-12*v+8*w-6*q,12*v-12*w+11*q,4*w-6*q,q
    def slope(x):return B+x*(2*C+x*(3*D+4*E*x))
    # Common scale 24*4 for endpoints and 24*6 for middle.
    x0=values[t]*96
    x4=values[t+1]*96
    x1=x0+slope(z)
    x3=x4-slope(z+1)
    x2=144*values[t]+3*slope(z)+C+3*D*z+6*E*z*z
    return max(abs(x0)//96,abs(x1)//96,abs(x2)//144,abs(x3)//96,abs(x4)//96)+1
def full():
    s=get('same_nodes.json')
    a=get('abel_nodes.json')
    grid=get('mesh.json')
    assert len(s)==len(a)==47509
    pos=0
    rows=[]
    maxima=[]
    for n,d,rem in grid:
        ee=[];hh=[];jj=[];yy=[]
        for t in range(d+1):
            r=F(n*d+t,d)
            x,y,z=[F(u+v,Q) for u,v in zip(a[pos],s[pos])]
            E=r-x
            H=(r*r-1)/2-y
            J=(r-1)**2*(r+2)/6-z
            ee.append(int(E*unit))
            hh.append(ceil(abs(H)*unit))
            jj.append(ceil(abs(J)*unit))
            yy.append(int((E+beta*H+lam*J)*unit))
            pos+=1
        err=3*allowance(n+1)
        start=0
        if n==1:
            start=215
            short=max(cell(ee,i) for i in range(start))+rem+err
            mx=max(hh[:start+1])
            print('short: E0, H0(A), J0(A), max nodal H0',short,hh[start],jj[start],mx)
            assert short+1000<17000000 and mx+1+21+F(17000000,982)<160000
            assert hh[start]+1+20<25000 and jj[start]+1+20<2000
        val,worst=max((cell(yy,t),t) for t in range(start,d))
        total=val+rem+err
        rows.append([n,d,start,worst,val,rem,err,total])
        maxima.append(total)
    assert pos==47509 and len(rows)==519
    print('first 18',maxima[:18])
    print('sums of Bernstein, remainder, allowance, total',*[sum(r[i] for r in rows) for i in range(4,8)])
    print('sums by blocks',[sum(maxima[i:j]) for i,j in [(0,3),(3,15),(15,35),(35,110),(110,175),(175,300),(300,519)]])
    assert sum(maxima)<170000000
    with (base/'rings.csv').open('w',newline='',encoding='ascii') as f:
        cs=csv.writer(f)
        cs.writerow(['n','d','first_cell','max_cell','bernstein','remainder','node_allowance','upper_1e-12'])
        cs.writerows(rows)
def transfer():
    # Count intersections from each lag, reversing the original sum.
    b=F(21,10)
    upper=0
    assert 1+2*h<F(706,491) and 40*h<b
    for k in range(1,521):
        lo=max(k,ceil(k*(1+34*h)-b)-1,1)
        hi=min(519,(k*(1+40*h)+b)//1)
        upper+=max(0,hi-lo+1)*F(42,k)*(1+beta*b/2+lam*b*b/4)
    print("transfer bound",ceil(50*upper))
    assert ceil(50*upper)<12000000
    assert 3*F(5,10**11)/(4*h)<F(1,10**9) and F(5,4*10**11)<F(2,10**11)
    print('mD/32 times 1e12 rounded down',int(F(39,1000)*5*h/32*unit))
if __name__=='__main__':
    import contextlib
    with (base/'independent.txt').open('w',encoding='ascii') as f,contextlib.redirect_stdout(f):
        verify()
        transfer()
        full()
        print('PASS')
    print((base/'independent.txt').read_text(encoding='ascii'))
