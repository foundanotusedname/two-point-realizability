"""Independent common data and rational spline formulas. No imports from the submission."""
from fractions import Fraction as F
from math import comb as C, factorial as fac, isqrt, ceil, lcm, prod
from pathlib import Path
from functools import cache
from collections import defaultdict
from zipfile import ZipFile
import hashlib,json,sys
if not __debug__: raise RuntimeError("Run with assertions enabled")
base=Path(__file__).resolve().parent
with ZipFile(base.parents[1]/"TwoPoint_A/A14-review.zip") as z:
    raw=z.read("TwoPoint_A/experiments/mixA14.json")
assert hashlib.sha256(raw).hexdigest()=='ca14fa9d79e22d224fbb172b094f038337528596ae89a2be5596dcc45286bb54'
data=json.loads(raw)
P=10**45
def atan(q,m):
    return sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(m))
piL=16*atan(5,48)-4*atan(239,13)
piU=16*atan(5,49)-4*atan(239,12)
p=int(P*piL)
assert p==int(P*piU) and 3<piL<piU<F(22,7)
h=F(p-P,44*P)
beta=F(9,20)/h
lam=F(3,25)/h**2
W=sum(a[2]+a[3] for a in data)
Q=10**27
def diff(a,n):
    return [sum(C(n,j)*(-1)**j*a[i-j] for j in range(n+1) if 0<=i-j<len(a)) for i in range(len(a)+n)]
marg=[sum(a[2]+a[3] for a in data if a[0]==i) for i in range(39)]
def store(name,obj):
    (base/name).write_text(json.dumps(obj,separators=(',',':')),encoding='ascii')
def get(name):
    return json.loads((base/name).read_bytes())
def mesh():
    return [(n*d+t,d) for n,d,rem in get("mesh.json") for t in range(d+1)]
