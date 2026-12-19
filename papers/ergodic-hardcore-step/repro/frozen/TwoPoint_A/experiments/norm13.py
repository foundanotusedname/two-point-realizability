"""Exploratory quadrature with a specified candidate. No rigorous error bounds."""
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
import numpy as np
from searchA12 import grids
N=44
i,j=grids(44,22,5)[4:]
z0=np.load(sys.argv[1])
d0=int(z0['d0'])
T=10**15
w0=z0['w']+z0['w0']
data=[[int(x-5),int(y),round(T*float(w)),*[round(T*float(u)) for u in v]] for x,y,w,v in zip(i,j,w0,z0['v'].T) if round(T*float(w))>0]
dbase=float(z0['d'])
data+=[[x,-1,round(dbase*T*float(h)**2*d0),*([0]*11)] for x in range(d0,39)]
W=sum(z[2] for z in data)
print('weight',W,dbase,d0,flush=True)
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
G=lcm(d0,*(b.denominator for t in B.values() for _,_,b in t))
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
CUT=350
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
            if j>=0:jx[j]+=w-b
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
print('G fifth coefficient bound',max(60000000,504*H5[5]//W+1),flush=True)
Dcross=4*sum(d*Fr(22,7)**j*H5[j] for j,d in enumerate([0,120,240,120,20,1]) if j)
def db(n):
    lo=max(1,7*(n+1)//22-1)
    return int((sum(ders[lo-1:n+1])+Dcross*(n+1)/n**5)/W)+1

# table of cross contributions for t in [0,pi], step 1/K
K=8000
Q=10**20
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
                if row[1]<0:continue
                for u,d,v in Z[row[1]]:
                    z[u][d]+=(row[2]-row[3])*L0*v*fac(11)
            continue
        for m,u,d,v in sidejumps(min(k,12)):
            z[l*m+s*u][d+6]+=(L0//l**6)*v*(1 if s==1 else (-1)**(d+1))
    for row in data:
        if row[1]>=0:continue
        for m,cc in enumerate(C,row[0]):
            for u,sg in [(-d0,1),(d0,-1)]:
                z[k*m+u][6]+=sg*cc*row[2]*(G//d0)*(L0//k**6)*(fac(11)//720)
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
        if j<0:continue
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

from scipy.integrate import cumulative_simpson
def eval13():
    nr=48
    R=[(k,nr) for k in range(nr,CUT*nr+1)]
    A=tabulate()
    V=rownum(R)
    r=np.array([X/Y for X,Y in R])
    E=np.array([((Q*X)//Y-x-crossnum(X,Y,A))/Q for (X,Y),x in zip(R,V)])
    print('cross',int(perf_counter()-clock),flush=True)
    def rec(E):
        return -cumulative_simpson(E[::-1],dx=1/nr,initial=0)[::-1]
    H=rec(E)
    J=rec(H)
    D=float(h)*d0
    F=E+2.25/D*H+3/D**2*J
    def norms(E):
        u=np.max(abs(E[:-1].reshape(-1,nr)),axis=1)
        b=[0,1,4,10,30,60,100,150,200,300,CUT-1]
        return np.round([sum(u[x:y])*1.e6 for x,y in zip(b,b[1:])]+[sum(u)*1e6],4)
    for val in [E,H,J,F]:print('units 1e-6',norms(val))
    print('E H J F average start',E[0],H[0],J[0],F[0])
    np.savez('norm_'+sys.argv[1],E=E,H=H,J=J,F=F,r=r)
if __name__=='__main__':eval13()
