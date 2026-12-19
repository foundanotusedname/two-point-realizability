"""Verify the planar step endpoint. Standard library, no floating decisions."""
import json
from pathlib import Path
from math import factorial as fac,comb,isqrt
from fractions import Fraction as Fr

from collections import defaultdict
from time import perf_counter
if not __debug__: raise RuntimeError("Do not use -O")

clock=perf_counter()
P=10**45
PI=3141592653589793238462643383279502884197169399
assert len(str(PI))==46
def atan(n,j):
    return sum(Fr((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(j))
assert PI < P*(16*atan(5,40)-4*atan(239,11)) < P*(16*atan(5,41)-4*atan(239,10)) < PI+1
L=PI-P
h=Fr(L,44*P)

import sys
d0=5
path=Path(__file__).with_name('mixA14.json')
records=json.loads(path.read_text())
D0=5*h
c1=Fr(9,4)/D0
c2=3/D0**2
def block(l,s,k):return Fr(max(0,l-k)*s**k,l)
def lag(r,k):
    return r[7+k]+sum(v*block(L,s,k) for v,(L,s) in zip(r[4:8],[(5,1),(5,-1),(10,1),(10,-1)]))
data=[]
for row in records:
    assert len(row)==20 and all(type(x) is int for x in row)
    i,j,res,w,*b=row
    assert 2<=i<=38 and (-1<=j and (j>=0 and 2*(j+1)<=i or j==-1 and i>=5))
    assert min(res,w,*b[:4])>=0 and all(t%10==0 for t in b[:4])
    assert sum(b[:4])+2*sum(map(abs,b[4:]))<=w and w+res>0
    co=[lag(row,k) for k in range(1,13)]
    assert all(v.denominator==1 and abs(v)<=w for v in co)
    data.append([i,j,res+w,*map(int,co)])
W=sum(r[2] for r in data)
# x=(a-1)/h, y=(z-1)/h. Construct normalized y-splines by
# Cox-de Boor using powers of (y-u) at each break point u.
def bpiece(j,p,u):
    knots=lambda i:2*max(0,i-5)
    if not p:
        return [int(knots(j)<=u<knots(j+1))]
    ans=[Fr(0)]*(p+1)
    for idx,d,q,sign in [(j,knots(j+p)-knots(j),u-knots(j),1),
                         (j+1,knots(j+p+1)-knots(j+1),knots(j+p+1)-u,-1)]:
        if d:
            for k,t in enumerate(bpiece(idx,p-1,u)):
                ans[k]+=Fr(q,d)*t
                ans[k+1]+=Fr(sign,d)*t
    return ans
def shift(c,u):
    return [sum(comb(j,i)*c[j]*u**(j-i) for j in range(i,len(c))) for i in range(len(c))]
def zparts(j):
    out=[]
    length=2*min(6,j+1)
    last=[Fr(0)]*6
    for u in range(max(0,2*(j-5)),2*(j+1)+1,2):
        now=[x*Fr(6,length) for x in bpiece(j,5,u)]
        out.extend((u,d,b-a) for d,(a,b) in enumerate(zip(last,now)) if a!=b)
        last=shift(now,2)
    return out
from math import lcm
B={j:zparts(j) for j in {z[1] for z in data if z[1]>=0}}
G=lcm(d0,5,*(b.denominator for t in B.values() for _,_,b in t))
Z={j:[(u,d,int(b*G)) for u,d,b in t] for j,t in B.items()}
def diff(a):
    return [x-y for x,y in zip(a+[0],[0]+a)]
C=[(-1)**i*comb(6,i) for i in range(7)]
f=[sum(t[2] for t in data if t[0]==i) for i in range(39)]
def dn(d):
    g=f
    for _ in range(d): g=diff(g)
    return g
H5=[max(map(abs,dn(d)))*21**(d+1) for d in range(6)]
H6=sum(map(abs,dn(6)))*21**6
assert Fr(44*P,L)<21
print('weights',len(data),W,'denominator',G,'norms',H5,H6,flush=True)

# C0(t), C1(t), C2(t). Array made by integrating six-node interpolants.
CUT=520
K=32768
Q=10**27
JMIN=160
assert PI*K//(P*CUT)>JMIN+4
def polys():
    # 120 times polynomial coefficients in s for nodes at j-3,...,j+2 with x=j-s
    out=[]
    for l in range(-3,3):
        a=[1]; den=1
        for i in range(-3,3):
            if i!=l:
                a=[-i*b-d for b,d in zip(a+[0],[0]+a)]
                den*=l-i
        assert 120%den==0
        out.append([x*(120//den) for x in a])
    return list(zip(*out))
CP=polys()
def cumulative(A):
    # t=integer/K, on cell [j-1,j] use the basis CP.
    C=[(0,0,0)]*len(A)
    Z=10**45
    LCM=lcm(*range(1,19))
    S=T=0
    for j in range(len(A)-3,JMIN-1,-1):
        b=A[j-3:j+3]
        c=[sum(a*v for a,v in zip(t,b)) for t in CP]
        C[j]=(A[j],(j*S)//Z,(j*S-j*j*T)//Z)
        # Integrals of P(j-s)(j-s)^(-2) and P(j-s)(j-s)^(-3) ds
        V=[sum(x*(LCM//(i+l+1)) for i,x in enumerate(c)) for l in range(13)]
        g=sum((l+1)*v*j**(12-l) for l,v in enumerate(V))
        f=sum(comb(l+2,2)*v*j**(12-l) for l,v in enumerate(V))
        S+=g*Z//(120*LCM*j**14)
        T+=f*Z//(120*LCM*j**15)
    assert max(max(abs(x) for x in a) for a in C)<10*Q
    return C
def six(A,i,s,d):
    # evaluate at i+s/d, nodes i-2..i+3
    a,b,c,e,f,g=A[i-2:i+4]
    u=s+2*d;v=s+d;x=s-d;y=s-2*d;z=s-3*d
    j0=-v*s*x*y*z;j1=5*u*s*x*y*z;j2=-10*u*v*x*y*z
    j3=10*u*v*s*y*z;j4=-5*u*v*s*x*z;j5=u*v*s*x*y
    return tuple(j0*a[l]+j1*b[l]+j2*c[l]+j3*e[l]+j4*f[l]+j5*g[l] for l in range(3))
def crossnum(X,Y,A):
    d=P*X;dx=PI*K*Y
    a=b=c=0
    for v in range(dx,dx*(X//Y+1),dx):
        i,r=divmod(v,d)
        p,q,t=six(A,i,r,d)
        a+=p;b+=q;c+=t
    e=120*d**5
    return a//e,b*X//(e*Y),c*X**2//(e*Y**2)
def tabulate():
    # The unit D is an exact multiple of the denominators of knots and table nodes.
    D=44*P*K
    def series(b,c,m):
        x=b*D//c
        q=x*x//D
        total=0
        for i in range(m):
            total+=x//(2*i+1)
            x=x*q//D
        return 2*total
    logs=[0]*16+[series(j-16,j+16,450) for j in range(16,114)]
    assert Fr(3,4)**901*10**80<1 and Fr(1,32)**43*10**60<1
    def log(y):
        j=16*y//D
        assert 16<=j<=113 and 32*(16*y-j*D)<=16*y+j*D
        return logs[j]+series(16*y-j*D,16*y+j*D,21)
    def vec(a,t):
        v=isqrt(a*a-t*t)
        z=[log(a+v),v]
        b=a
        for m in range(2,6):
            z.append((v*b*D+(m-1)*t*t*z[-2])//(m*D*D))
            b=b*a//D
        return z
    J=[]
    for i,x in enumerate(dn(6)):
        if not x: continue
        a=D+i*L*K
        J.append((a,[x*comb(5,m)*(-a)**(5-m)*D**m for m in range(6)]))
    def one(t):
        base=max(t,27*D//25)
        u=vec(base,t)
        g=0
        for a,c in J:
            if a<=t:continue
            s=vec(a,t)
            g-=sum(cc*(x-y0) for cc,x,y0 in zip(c,s,u))
        return Q*g//(60*W*(L*K)**6)
    out=[]
    for i in range(22*K//7+7):
        out.append(one(i*(D//K)))
        if i%30000==0:print('G nodes',i,int(perf_counter()-clock),flush=True)
    assert min(out)>=-10 and max(out)<=6*Q
    print('cross table',len(out),out[:3],out[-2:],int(perf_counter()-clock),flush=True)
    return out


if __name__=='__main__':
    import hashlib
    A=cumulative(tabulate())
    print('test cross',crossnum(5,1,A),crossnum(300,1,A),int(perf_counter()-clock))
    b=json.dumps(A).encode()
    print('cache hash',hashlib.sha256(b).hexdigest())
    path.with_name('cross14cache.json').write_bytes(b)
