"""Independent exact cyclic dual check, first at N=512 and then on smaller and larger words."""
from fractions import Fraction as F
from pathlib import Path
from random import Random
import json

def dual(n):
    v=[0]*63
    c=0
    v[0]=10
    for k in range(1,11):
        L=6*k+3
        w=21-2*k
        c+=w*k*(k+1)
        v[0]-=2*k*w*L
        for d in range(1,L):
            v[d]+=2*w*((L-d)+(-1)**k*(1,0,-1,0)[d%4])
    return c*n,v

def evaluate(x):
    n=len(x)
    a,v=dual(n)
    return a+sum(v[d]*sum(x[i]*x[(i+d)%n] for i in range(n)) for d in range(len(v)))

def source(x):
    n=len(x)
    pos=[i for i,z in enumerate(x) if z]
    if not pos:return 0
    points=(pos+[a*n+i for a in range(1,12) for i in pos])
    g=0
    for i in range(len(pos)):
        dx=[points[i+j]-points[i]+2*j for j in range(11)]
        rx=sum((1,0,-1,0)[s%4] for s in dx)
        ry=sum((0,1,0,-1)[s%4] for s in dx)
        assert rx**2+ry**2>=1
        g+=rx**2+ry**2-1
    return g

def moment(n,p):
    def C(d):
        return p if d==0 else 0 if d<3 else p*p/2 if d==3 else p*p
    c,v=dual(n)
    value=c+sum(w*((n-d)*C(d)+d*C(n-d)) for d,w in enumerate(v))
    delta=1-6*p
    assert 36*value==n*(73150*delta**2+14020*delta-50)+21630*(1-delta)**2
    return value

def check():
    if not __debug__:
        raise SystemExit("Use Python without -O for exact checks")
    rnd=Random(70311)
    out=[]
    for n in (66,97,512,311,8192):
        for p in (F(1,6),F(1,7),F(0),F(1,9),F(99670,600000)):
            val=moment(n,p)
            if p==F(1,6) or n==8192:out.append(f'N={n} p={p} dual={val}')
        for z in ([],[0],[1],[0,1,0,0,0,0],[0,1,0],[1,1,0,1]):
            x=[int(bool(z)) and z[i%len(z)] for i in range(n)]
            assert evaluate(x)>=source(x)
        for _ in range(220 if n<600 else 15):
            p=rnd.choice([0.17,0.5,0.02,0.95])
            x=[int(rnd.random()<p) for _ in range(n)]
            assert evaluate(x)>=source(x)
    assert moment(433,F(1,6)) == F(-20,36)
    assert moment(512,F(1,6)) == F(-1985,18)
    out.append('N=433 p=1/6 dual=-5/9')
    assert 36*moment(512,F(1,6))==-3970
    assert moment(8192,F(99670,600000))<0
    def pol(d):return 73150*d*d+14020*d-50
    low,high=F(350233360755,10**14),F(350233360756,10**14)
    assert pol(low)<0<pol(high)
    out.append(f'delta_root in ({float(low):.14f},{float(high):.14f})')
    c,v=dual(512)
    data=dict(N=512,constant=c,linear=v[0],cyclic_lags=v[1:],rule="sum over all start sites i of X_i X_((i+d) mod 512), d=1,...,62",lower=0)
    expected=json.loads(Path(__file__).with_suffix('.json').read_text(encoding='utf8'))
    assert expected == data, "The archived integer certificate differs from its reconstruction"
    assert (v[1]+2*v[2]+F(3,2)*v[3])==21630
    out.append('Integer certificate matches all 62 lags. Seam coefficient = 21630.')
    out+=['Exact target moments and 925 direct cyclic word checks passed.','OK']
    return '\n'.join(out)
if __name__=='__main__':
    s=check()
    print(s)
