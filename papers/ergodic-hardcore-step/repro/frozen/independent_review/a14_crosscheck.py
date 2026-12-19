"""Independent A14 moment and reserve checks. Python 3.10+, standard library only."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import comb
from zipfile import ZipFile
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

root = Path(__file__).resolve().parents[1]
base = root / "TwoPoint_A"
package = base / "A14-review.zip"
assert sha256(package.read_bytes()).hexdigest() == "08fce7889b058129a8ba0bf0b97c4d818d6559b4b423e516fe09b1d7e28017b1"
with ZipFile(package) as z:
    assert len(set(z.namelist())) == len(z.namelist()) == 49
    for name in z.namelist():
        expected = base / "A14_PACKAGE.md" if name == "README.md" else root / name
        assert expected.read_bytes() == z.read(name), name
print("49 archive entries match the source files.")

def atan(n, length):
    return sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(length))

scale = 10**45
p = int(scale * (16*atan(5, 40) - 4*atan(239, 11)))
assert p+1 > scale * (16*atan(5, 41) - 4*atan(239, 10))
h = F(p-scale, 44*scale)
D = 5*h
A = F(706, 491)
records = json.loads((base / "experiments/mixA14.json").read_text())
assert len(records) == 274
W = sum(row[2]+row[3] for row in records)
assert W == 10000000009549612
reserve = {}
for i, j, b, w, *other in records:
    assert 2 <= i <= 38 and ((j == -1 and i >= 5) or (j >= 0 and i >= 2*(j+1)))
    assert len(other) == 16 and min(b,w,*other[:4]) >= 0
    assert sum(other[:4])+2*sum(map(abs,other[4:])) <= w
    assert (i,j) not in reserve
    reserve[i,j] = F(b,W)

# Integral over a unit six-cube as the sixth forward difference of
# a sixth antiderivative. Obtain directed log errors independently of params14.
B = 10**40
def log_bounds(x):
    t = (x-2)/(x+2)
    assert abs(t) <= F(1,3)
    power = t
    floor_sum = 0
    for n in range(50):
        floor_sum += (2*power*B)//(2*n+1)
        power *= t*t
    assert 2*abs(power)*B < 101*(1-t*t)
    return F(floor_sum-1,B),F(floor_sum+51,B)

logs = {i:log_bounds(1+i*h) for i in range(2,45)}
def inverse_moment(i,k):
    assert k in (1,3)
    den = 120 if k == 1 else 12
    lo = hi = F(0)
    for j in range(7):
        x = 1+(i+j)*h
        weight = (-1)**j * comb(6,j)*x**(6-k)/(h**6 * den)
        a,b = logs[i+j]
        lo += weight*(a if weight > 0 else b)
        hi += weight*(b if weight > 0 else a)
    assert 0 < lo <= hi < 1 and hi-lo < F(1,10**24)
    return lo,hi

inverses = {(i,k):inverse_moment(i,k) for i in range(2,39) for k in [1,3]}
# Telescoping tail. k^-3 = (1-1/(4k^2))^2 * ((k-1/2)^-2-(k+1/2)^-2)/2.
N = 10000
subtotal = sum(B//(j**3) for j in range(1,N+1))
tail = F(2,(2*N+1)**2)
zlo = F(subtotal,B) + (1-F(1,4*(N+1)**2))**2*tail
zhi = F(subtotal+N,B) + tail
assert 1 < zlo < zhi < F(5,4) and zhi-zlo < F(3,10**17)

def gamma_bounds(i,j):
    a = 1+(i+3)*h
    if j == -1:
        offset, multiplier = F(0),D**2/3
    else:
        # Normalized B-spline as a uniform simplex projection on its seven knots.
        z = [1+2*h*max(0,l-5) for l in range(j,j+7)]
        offset = a-2*sum(z)/7
        multiplier = (sum(z)**2+sum(x*x for x in z))/56
    b,c = inverses[i,1]
    d,e = inverses[i,3]
    const = F(1,3)-a/12-offset/4
    return const-(multiplier*c+e*zhi)/4,const-(multiplier*b+d*zlo)/4

gamma = {(i,j):gamma_bounds(i,j) for i,j in reserve}
assert all(type(a) is F and type(b) is F for a,b in gamma.values())
lo,hi = [sum((b+w)*gamma[i,j][s] for i,j,b,w,*_ in records)/W for s in (0,1)]
dlo = gamma[34,-1][0]-gamma[34,0][1]
dhi = gamma[34,-1][1]-gamma[34,0][0]
assert F(8,10**12) < lo <= hi < F(9,10**12)
assert F(1,5) < dlo <= dhi
tlo,thi = lo/dhi,hi/dlo
assert F(30315,10**15) < tlo <= thi < F(30316,10**15)
for label,a,b in [('gamma0',lo,hi),('Delta',dlo,dhi),('transfer',tlo,thi)]:
    assert type(a) is F and type(b) is F
    print(label, 'outward bounds x 10^-18:', (a*10**18)//1, -((-b*10**18)//1))
assert 1+D < A and 2*A < F(p,scale)
assert min((reserve[i,-1]-thi)/(h*D) for i in range(5,37)) > F(449,10000)
assert min(6*reserve[i,j]/(h**2*2*min(j+1,6)) for i in range(20,27) for j in range(10)) > F(9,1000)
assert (A-1)/h > F(89,10) and (2*A-1)/h < F(387,10)
assert 25*h < F(122,100) and 27*h > F(131,100) and A < 1+10*h
loss = (F(17,10)**5+F(7,10)**5)/120
assert loss < F(13,100) and F(449,10000)*(1-loss) > F(39,1000)
assert 8*F(17,10**6) < F(9,1000)*F(9,100)
assert 2*F(222,100)-A > 3 and F(210,1)/F(9,100) < 2400
assert F(2)+25*(3-A)+F(62,100)*160 < 141
assert 2400+3*(10*160+51*141) < 30000
limit = F(39,1000)*D/32
need = F(170+12+30+54,10**6)
assert need/limit < F(9,10)
print("Supplied envelope / admissible bound (display only):",float(need/limit))
print("Exact moment, reserve and final arithmetic checks passed.")
print("The radius envelope itself is checked separately by TwoPoint_A/auditA14.py.")
