"""Independent cross-row checks for TABLE_A14 §§3–4, from A14-review.zip.
Run py -3 -B cross_verify.py. Requires mpmath for numerical stress tests.
The only code imported from the archive is the grid14 target under test.
The error budget below uses rationals. Quadrature serves only as a diagnostic.
"""
from pathlib import Path
import contextlib, io, json, zipfile, hashlib, math
from fractions import Fraction as F
import mpmath as mp

if not __debug__:
    raise RuntimeError("Do not optimize out checks")

home = Path(__file__).resolve().parent
archive = home.parents[1] / 'TwoPoint_A' / 'A14-review.zip'
digest = hashlib.sha256(archive.read_bytes()).hexdigest()
assert digest == '08fce7889b058129a8ba0bf0b97c4d818d6559b4b423e516fe09b1d7e28017b1'
with zipfile.ZipFile(archive) as z:
    grid = z.read('TwoPoint_A/experiments/grid14.py')
    raw = z.read('TwoPoint_A/experiments/mixA14.json')
assert hashlib.sha256(grid).hexdigest() == 'f40770b51bb88bfdf2110fc6e932e6d6595012e7ee085ade7e62e20e8ebcf872'
rows = json.loads(raw)
weights = [sum(p+w for i, _, p, w, *_ in rows if i == ix) for ix in range(39)]
W = sum(weights)
P, K, Q = 10**45, 2**15, 10**27
mp.mp.dps = 80
p = int(mp.pi*P)
h = F(p-P, 44*P)
D = 44*P*K

def independent_bounds():
    # Weak derivative bounds, via binomial convolution of the original weights
    def difference(order, i):
        return sum((-1)**j*math.comb(order, j)*weights[i-j]
                   for j in range(order+1) if 0 <= i-j < len(weights))
    amp = [[abs(difference(k, i)) for i in range(39+k)] for k in range(7)]
    norms = [F(max(amp[k])*21**(k+1), W) for k in range(6)]
    tv = F(sum(amp[6])*21**6, W)
    assert norms[0] < F(111,100) and max(norms) < 520000 and tv < 3200000
    assert h*21 > 1 and 1+2*h > F(109,100)
    assert F(22,7) / F(4,5) < 4 and 4+F(2*4**3,3)+F(4**5,5) < 260
    # arcosh(4)<2.2 by the positive series for cosh
    assert sum(F(11,5)**(2*i)/math.factorial(2*i) for i in range(4)) > 4
    assert 2*norms[0]*F(11,5)<5 and 4 < 25*(F(109,100)**2-F(4,5)**2)
    # No truncation at ends of six-point templates
    i_min, i_max = p*K//(520*P)-2, p*K//P+3
    assert i_min >= 160 and F(i_min,K)>F(1,200)
    assert i_max < 22*K//7+4
    assert 2*F(22,7)*16 < 101 and F(100-16,100+16) < F(3,4)
    # Worst absolute errors in units 1/D. Atanh power recurrence propagates
    # at most 4 extra units per update, summation rounds each term once.
    logerr = 1
    for m,x in [(450,F(3,4)), (21,F(1,32))]:
        assert 2*x**(2*m+1)*D/(1-x*x)<1
        logerr += 1+2*sum(2+4*j for j in range(m))
    assert logerr < 3*10**6
    I = [logerr, 1]
    b = 0
    for m in range(2,6):
        I.append(1+4**(m-1)+4*b+16*I[-2])
        b = 4*b+1
    assert max(I)<10**11
    raw_err = F(1,Q) + F(2*max(I)*64*21**6*5**5,60*D)
    assert raw_err < F(2,Q)
    g_small = F(1440)*F(100,29)**7
    var = g_small+520*tv
    assert g_small<9*10**6 and var<17*10**8
    # At most five cells share the variation for smooth approximants.
    pt = F(9,600*K**5)*var
    integrated = F(45,600*K**6)*var
    sm = F(9,720*K**6)*g_small
    # S and T separately. The weights t/u^2 and t^2/u^3 have mass <=1.
    tail = F(6*220,160**13)
    rounding = F(110000**3,Q*10**45)
    cnode = 2*(3*raw_err+sm+integrated*F(100,79)+tail+rounding)+F(1,Q)
    assert cnode < F(2,10**18)
    high = 520*max(norms)
    a = b = F(8)
    for k in range(1,7):
        a,b = ((abs(2-k)*a+high)*F(100,79),(abs(3-k)*b+a)*F(100,79))
    c6 = max(a,b)
    for lower,upper in [(F(1,200),F(1,5)),(F(1,5),F(4,5))]:
        H = [2*math.factorial(j+2)/(F(109,100)-upper)**(j+3) for j in range(5)]
        c6=max(c6,H[4],sum(math.comb(3,j)*H[j]*math.factorial(3-j)/lower**(4-j)
                            for j in range(4)))
    assert c6 < 10**12
    # pi replacement by p/P. All first derivatives < 3e8 on these templates.
    g_error = pt + 3*raw_err + F(3*10**8,P)
    c_error = F(9,720*K**6)*c6 + 3*cnode + F(3*10**8,P)
    assert g_error<F(1,10**14) and c_error<F(2,10**17)
    # Include one final Q-floor per cross coordinate, 520 worst-case
    # same-row terms and one last truncation at 1e-12 as in check14.py.
    ratios=[]
    for v in range(2,521):
        node=v*(g_error+(10*v+51*v*v)*c_error)+62*F(1+401*v,Q)
        budget=2+math.ceil(F(v,100)+F(v*v,5000)+F(51*v**3,50000))
        ratios.append((node*10**12+1)/budget)
    assert max(ratios)<1
    return dict(template=[i_min,i_max],I_errors_in_D_units=I,
                **{k:format(float(v),'.12g') for k,v in
                dict(f=norms[0],max_norm=max(norms),tv=tv,G6=var,C6=c6,
                     raw_G=raw_err,integrated_G=integrated,node_C=cnode,
                     query_G=g_error,query_C=c_error,node_budget_ratio=max(ratios)).items()})

def target():
    # Redirect precisely the read of mixA14.json to the frozen member.
    env = dict(__file__='grid14.py', __name__='grid_under_test', frozen=raw.decode())
    assert grid.count(b'path.read_text()')==1
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(grid.replace(b'path.read_text()',b'frozen'),'grid14.py','exec'),env)
        assert (env['PI'],env['Q'],env['K'],env['h']) == (p,Q,K,h)
        A = env['cumulative'](env['tabulate']())
    return A,env['six']

# On each spline interval, use a polynomial about its LEFT endpoint.
# This does not rely on the original left-truncated powers or its I_m.
hmp = mp.mpf(h.numerator)/h.denominator
coef = [[sum(w*(-1)**j*math.comb(6,j)*math.comb(5,d)*(l-i-j)**(5-d)
             for i,w in enumerate(weights) for j in range(7) if i+j<=l)
         for d in reversed(range(6))] for l in range(2,44)]

def direct(t,nodes):
    # a=t*cosh u removes the square-root singularity. After exchanging
    # integrations, the three integrands are f(a) times 2, 2*tanh^2 u,
    # and tanh^2 u-u*tanh u*sech^2 u.
    val = [mp.mpf(0)]*3
    for l,c in enumerate(coef,2):
        a = 1+hmp*l
        if a+hmp<=t:
            continue
        x0 = mp.acosh(max(1,a/t))
        x1 = mp.acosh((a+hmp)/t)
        for z,w in nodes:
            u = ((x1-x0)*z+x0+x1)/2
            ch = mp.cosh(u)
            q = mp.tanh(u)
            y = mp.polyval(c,(t*ch-a)/hmp)*w*(x1-x0)/2
            val[0] += 2*y
            val[1] += 2*q*q*y
            val[2] += (q*q-u*q/ch**2)*y
    return [x/(120*hmp*W) for x in val]

def stress():
    num = lambda x:mp.nstr(x,12)
    A,six = target()
    pts = {
        'pi/520': mp.pi/520, 'pi/519': mp.pi/519,
        't=.2':mp.mpf('.2'), 't=.8':mp.mpf('.8'),
        'min_template': mp.mpf(p*K//(520*P)-2)/K,
        'pi':mp.pi, 'pi/A':mp.pi*491/706, 'pi/2':mp.pi/2,
        'support_minus':1+44*hmp-mp.mpf(1)/(2*K),
        'first_raw':mp.mpf(160)/K}
    # Test both sides of all active knots at fractional grid offsets.
    for i in range(2,45):
        for sign in (-1,1):
            pts['knot%d_%+d'%(i,sign)] = 1+i*hmp+mp.mpf(sign)*3/(7*K)
    rules = [list(zip(*mp.gauss_quadrature(n,'legendre'))) for n in (16,26)]
    maxima = [mp.mpf(0)]*3
    at = [None]*3
    discrepancy = mp.mpf(0)
    samples = []
    for name,t in pts.items():
        j,s = divmod(int(mp.nint(t*P*K)),P)
        y = [mp.mpf(v)/(Q*120*P**5) for v in six(A,j,s,P)]
        if name=='first_raw':
            y=[mp.mpf(v)/Q for v in A[160]]
        d1,d2 = [direct(t,r) for r in rules]
        discrepancy=max(discrepancy,*[abs(x-z) for x,z in zip(d1,d2)])
        errs = [abs(x-z) for x,z in zip(y,d2)]
        for k in range(3):
            if errs[k]>maxima[k]:
                maxima[k]=errs[k]
                at[k]=name
        samples.append([name,mp.nstr(t,22),*[num(x) for x in errs]])
    assert discrepancy < mp.mpf('1e-30')
    assert maxima[0] < mp.mpf('1e-14') and max(maxima[1:]) < mp.mpf('2e-17')
    return dict(method='mpmath '+mp.__version__+' at 80 dps, Legendre orders 16 and 26. Diagnostic only.',
                count=len(pts), max_quadrature_gap=num(discrepancy),
                max_abs_errors=list(map(num,maxima)),worst_at=at,
                columns=['probe','t','abs_G','abs_C1','abs_C2'],samples=samples)

if __name__=='__main__':
    info=dict(zip_sha256=digest, bounds=independent_bounds())
    print(info,flush=True)
    info['diagnostic']=stress()
    print({k:v for k,v in info['diagnostic'].items() if k!='samples'})
    (home/'cross_results.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
