"""Audit a continuous planar pair law. Standard Python only, no optimisation."""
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
path=Path(__file__).with_name('mixA12.json')
data=json.loads(path.read_text())
W=sum(z[2] for z in data)
assert W==10000000001072
for i,j,w,*v in data:
    assert all(type(g)==int for g in [i,j,w,*v])
    assert 2<=i<=38 and 0<=j<=21 and 2*(j+1)<=i and len(v)==11
    assert 0< w and 2*sum(map(abs,v))<=w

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
B={j:zparts(j) for j in {z[1] for z in data}}
G=lcm(*(b.denominator for t in B.values() for _,_,b in t))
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
# tail, sums over integer intervals from CUT on
CUT=500
def tail():
    J=[0]*7
    for j in Z:
        g=[sum(t[2] for t in data if t[0]==i and t[1]==j) for i in range(39)]
        for d in range(7):
            J[d]+=sum(abs(x)*(Fr(1)+Fr(3,61)*(i+6-d))**(5+d) for i,x in enumerate(g))*21**d
            g=diff(g)
    assert Fr(3,61)>Fr(L,44*P)
    T=sum(720*comb(6,d)*J[d]/fac(d) for d in range(7))/W
    # Bessel recursion (D-j/a) for j=1,...,6
    coef=[1]
    for r in range(1,7):
        coef=[x-y*(2*r-1-i) for i,(x,y) in enumerate(zip([0]+coef,coef+[0]))]
    E=(sum(abs(c)*Fr(H5[d],W)*Fr(22,7) for d,c in enumerate(coef[:-1]))+Fr(H6,W))
    print('Bessel coefficients, norm upper:',coef,int(E)+1)
    same=Fr(21,10)*T/6**6 / (5*(CUT-5)**5)
    cross=Fr(21,20)*E/(2**5) / (4*(CUT-1)**4)
    print('tails x 1e12',int(same*10**12)+1,int(cross*10**12)+1,flush=True)
    return int((same+cross)*10**12)+1
tail12=tail()

# Supremum of |d^5/dr^5| on [n,n+1] times W, as an integer
def rowders():
    bound=[]
    for k in range(1,CUT+2):
        def block(t):
            return t[2+k] if k<=11 else 0
        g=[0]*39
        jx=[0]*22
        for i,j,w,*co in data:
            b=co[k-1] if k<=11 else 0
            g[i]+=w+b
            jx[j]+=w-b
        # for a side, take sup in x on each y-component
        def fifth(g):
            for _ in range(5): g=diff(g)
            return max(map(abs,g))
        if k<=12:
            S=0
            for j in Z:
                b=[0]*39
                for t in data:
                    if t[1]==j:b[t[0]]+=t[2]-block(t)
                S+=fifth(b)
        else:
            S=SS
        if k==12:SS=S
        z0=0
        if k==1:
            for t in range(0,45,2):
                z0=max(z0,abs(sum(jx[j]*v*120 for j in Z for u,d,v in Z[j] if d==5 and u<=t)))
            z0=Fr(z0,G)
        bound.append(1+int(21**6*(2*Fr(fifth(g),k**6)+Fr(S,(k+1)**6)+(Fr(S,(k-1)**6) if k>1 else z0))/4))
    return bound
ders=rowders()
assert 1+2*h>Fr(109,100) and Fr(L,44*P)<Fr(3,61)
assert 2*fac(6)*100**7 < 60000000*29**7
assert 2*252*H5[5] <= 260000000*W
assert 260000000*10**15 < 1600*20*6144**5
Dcross=4*sum(d*Fr(22,7)**j*H5[j] for j,d in enumerate([0,120,240,120,20,1]) if j)
def db(n):
    lo=max(1,7*(n+1)//22-1)
    return int((sum(ders[lo-1:n+1])+Dcross*(n+1)/n**5)/W)+1

# table of cross contributions for t in [0,pi], step 1/K
K=6144
Q=10**15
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
    out=[one(i*(D//K)) for i in range(22*K//7+5)]
    assert min(out)>=-10 and max(out)<=6*Q
    print('cross table',len(out),out[:3],out[-2:],int(perf_counter()-clock),flush=True)
    return out

# exact integer arithmetic in the five-node interpolation
def five(A,i,s,d):
    # nodes i-2..i+2, evaluate at i+s/d, denominator 24*d^4
    a,b,c,e,f=A[i-2:i+3]
    u,v=s-d,s+d
    return ((a*s*v*(s-2*d)-4*b*s*(s+2*d)*(s-2*d))*u+
       6*c*(s-2*d)*(s+2*d)*u*v+(-4*e*s*(s+2*d)*(s-2*d)+f*s*u*(s+2*d))*v)
def crossnum(X,Y,A):
    # radius X/Y. direct, all k<=r
    d=P*X
    dx=PI*K*Y
    s=0
    for v in range(dx,dx*(X//Y+1),dx):
        i,r=divmod(v,d)
        assert i>=2
        s+=five(A,i,r,d)
    return s//(24*d**4)
# Same row truncated power terms. Store exact coefficients for
# k*a and (k+-1)*a-+z in (r-k)/h, normalised by 4*11!*W*G*h.
def events(k):
    L0=max(k-1,1)**6*(k+1)**6*k**6
    z=defaultdict(lambda:[0]*12)
    for row in data:
        i,j,w=row[:3]
        b=row[k+2] if k<=11 else 0
        for m,c in enumerate(C,i):
            z[k*m][5]+=2*(w+b)*(L0//k**6)*c*G*(fac(11)//120)
    for l,s in [(k-1,1),(k+1,-1)]:
        if l==0:
            for row in data:
                for u,d,v in Z[row[1]]:
                    z[u][d]+=(row[2]-row[3])*L0*v*fac(11)
            continue
        for m,u,d,v in sidejumps(min(k,12)):
            z[l*m+s*u][d+6]+=(L0//l**6)*v*(1 if s==1 else (-1)**(d+1))
    # The polynomial vanishes beyond its support and integrates to one.
    end=max(z)+1
    mass=0
    poly=[0]*12
    for a,vals in z.items():
        for j,b0 in enumerate(vals):
            if b0:
                mass+=b0*(end-a)**(j+1)*(fac(12)//(j+1))
                for t in range(j+1):
                    poly[t]+=b0*comb(j,t)*(-a)**(j-t)
    assert not any(poly)
    assert mass == fac(12)*4*fac(11)*W*G*L0
    return L0,z
from functools import lru_cache
@lru_cache(None)
def sidejumps(k):
    out=defaultdict(int)
    for row in data:
        i,j,w=row[:3]
        b=row[2+k] if k<=11 else 0
        for u,d,v in Z[j]:
            t=(w-b)*v*fac(d)*(fac(11)//fac(d+6))
            for m,c in enumerate(C,i):out[m,u,d]+=c*t
    return [(m,u,d,v) for (m,u,d),v in out.items() if v]

def horner(c,x):
    y=0
    for t in reversed(c): y=y*x+t
    return y
def rownum(R):
    # R sorted grid points, pairs (X,Y) for X/Y
    H=10**18
    out=[0]*len(R)
    from bisect import bisect_left
    for k in range(1,CUT+1):
        e=bisect_left(R,k,key=lambda v:v[0]//v[1])
        if e==len(R):break
        d,z=events(k)
        norm=4*fac(11)*W*G*d*L*H**11
        u=sorted(z)
        off=0
        c=[0]*12
        jet=[0]*12
        if not u:continue
        for ind in range(e,len(R)):
            X,Y=R[ind]
            t=((X-k*Y)*44*P*H)//(Y*L)
            if t<u[0]*H:continue
            if t>u[-1]*H:break
            heap=False
            while off<len(u) and u[off]*H<=t:
                a=u[off]
                for j,b in enumerate(z[a]):
                    if b:
                        for i in range(j+1): c[i]+=b*comb(j,i)*(-a)**(j-i)
                off+=1
                heap=True
            if heap:
                jet=[x*H**(11-i) for i,x in enumerate(c)]
            v=horner(jet,t)
            assert v>=0,(k,t,v)
            out[ind]+=(v*Q*44*P)//norm
    print('rows',len(R),int(perf_counter()-clock),flush=True)
    return out

def diff_five(a):
    # Differences of a degree <=4 polynomial, including its extrapolated right value
    t=sum(x*y for x,y in zip([1,-5,10,-10,5],a))
    return [x-y for x,y in zip(a[1:]+[t],a)]
def run():
    # adjust interpolation mesh in each annulus
    R=[];grid=[]
    for n in range(1,CUT):
        b=db(n)
        d=5
        target=10**10//isqrt(10**8*n**3) # 10^6/n^1.5 (units 10^-12)
        while b*10**12>target*20*d**5:d+=1
        grid.append((n,len(R),d,(b*10**12)//(20*d**5)+1))
        R.extend((n*d+i,d) for i in range(d+1))
    print('grid',len(R),grid[:5],grid[-1],flush=True)
    A=tabulate()
    V=rownum(R)
    E=[(Q*X)//Y-x-crossnum(X,Y,A) for (X,Y),x in zip(R,V)]
    # Use the full five-node interval for the uniform error allowance.
    # Bernstein over subsegments gives exact maximum bound on polynomial.
    # output in units 1e-12
    out=[]
    bounds=[]
    for n,i,d,e in grid:
        q=E[i:i+d+1]
        s=0
        lo=hi=0
        for t in range(d):
            # Same degree-four interpolating polynomial, bounded on each unit interval
            # by its degree-4 Bernstein coefficients. Coefficients from forward differences.
            j=min(max(0,t-2),d-4)
            aa=q[j:j+5]
            b=[0]*5
            for k in range(5):
                b[k]=five(aa,2,t-j-2,1)
                aa=diff_five(aa)
            p0,p1,p2,p3,p4=b
            F=[24*p0,24*p1-12*p2+8*p3-6*p4,12*p2-12*p3+11*p4,4*p3-6*p4,p4]
            for k in range(5):
                y=sum(F[t0]*comb(k,t0)*(12//comb(4,t0)) for t0 in range(k+1))
                s=max(s,abs(y))
                lo=min(lo,y)
                hi=max(hi,y)
        bounds.append(tuple((u//(24*24*12)+1+3*(n+1)*1800)//1000+1+e for u in (-lo,hi)))
        out.append((n, (s//(24*24*12)+1+3*(n+1)*1800)//1000+1+e))
    print('error envelope',out[:12],flush=True)
    print('sum, tail, total x 10^12:',sum(u for n,u in out),tail12,sum(u for n,u in out)+tail12)
    print('max at node per n times 10^12:', [(n,max(map(abs,E[i:i+d+1]))//1000) for n,i,d,e in grid[:10]])
    pos=[(n,Fr(t,10**12*n-t)) for n,t in out]
    U=sum((16*n+8)*x for n,x in pos)+17*Fr(tail12,10**12-tail12)
    V=max(max(x for n,x in pos),Fr(tail12,CUT*10**12-tail12))
    print('row sum and sup upper, 1e-9 units:',int(U*10**9)+1,int(V*10**9)+1)
    # Exact bounds for each of the two signs
    print('Rational row and edge tests',flush=True)
    assert all(0<=u<10**9 for pair in bounds for u in pair)
    assert tail12 < 10**8
    def counts(n):
        return 9*n+5+isqrt(4*(2*n+1))+1
    def row(j):
        return sum(counts(n)*Fr(a[j],n*10**12-a[j]) for n,a in enumerate(bounds,1))+10*Fr(tail12,10**12-tail12)
    neg,pos=row(0),row(1)
    print('negative, positive correction budgets, units 1e-9:',int(neg*10**9)+1,int(pos*10**9)+1,flush=True)
    for j in range(2):
        print('sign',j, 'sum sup',sum(a[j] for a in bounds),max(a[j]//n for n,a in enumerate(bounds,1)))
    # 3*d is the induction bound, d=7/1000. log(3)>1.
    d=Fr(7,1000)
    assert V < Fr(16,10**6)
    assert (1-d)**2*V < d**2
    assert 3*(1-d)**2*neg < d*(1-3*d)
    assert pos <= Fr(3,1000)
    assert (1-d)*(1-Fr(3,1000)) > Fr(99,100)
    print('certified eta >= 0.990021')
    print('duration',round(perf_counter()-clock,3))
if __name__=='__main__':run()
