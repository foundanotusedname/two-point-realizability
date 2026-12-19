from grid14 import *
def events(k):
    L0=max(k-1,1)**6*(k+1)**6*k**6
    z=defaultdict(lambda:[0]*12)
    for row in data:
        i,j,w=row[:3]
        b=row[k+2] if k<=12 else 0
        for m,c in enumerate(C,i):
            z[k*m][5]+=2*(w+b)*(L0//k**6)*c*G*(fac(11)//120)
    for l,s in [(k-1,1),(k+1,-1)]:
        if l==0:
            for row in data:
                if row[1]<0:continue
                for u,d,v in Z[row[1]]:
                    z[u][d]+=(row[2]-row[3])*L0*v*fac(11)
            continue
        for m,u,d,v in sidejumps(min(k,13)):
            z[l*m+s*u][d+6]+=(L0//l**6)*v*(1 if s==1 else (-1)**(d+1))
    for row in data:
        if row[1]>=0:continue
        for m,cc in enumerate(C,row[0]):
            dd=d0 if row[1]==-1 else 5
            for u,sg in [(-dd,1),(dd,-1)]:
                z[k*m+u][6]+=sg*cc*(row[2]-(row[k+2] if k<=12 else 0))*(G//dd)*(L0//k**6)*(fac(11)//720)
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
        b=row[2+k] if k<=12 else 0
        if j<0:continue
        for u,d,v in Z[j]:
            t=(w-b)*v*fac(d)*(fac(11)//fac(d+6))
            for m,c in enumerate(C,i):out[m,u,d]+=c*t
    return [(m,u,d,v) for (m,u,d),v in out.items() if v]

def horner(c,x):
    y=0
    for t in reversed(c): y=y*x+t
    return y

def differences(t,d):
    for _ in range(d): t=diff(t)
    return t
def rowder(k,l):
    def co(t):return t[2+k] if k<=12 else 0
    def norm(a):return max(map(abs,differences(a,l)))
    g=[0]*39
    S={j:[0]*39 for j in [-1,*Z]}
    for t in data:
        i,j,w=t[:3];b=co(t)
        g[i]+=w+b
        S[j][i]+=w-b
    avg=sum(norm(S[j]) for j in Z)
    scale=21**(l+1)
    if k==1:
        if l==5:
            Y=max(abs(sum(sum(S[j])*v*120 for j in Z for u,d,v in Z[j] if d==5 and u<=y)) for y in range(0,45,2))
            short=Fr(Y,G)
        else:
            short=Fr(0)
            for y in range(0,45,2):
                a=[sum(sum(S[j])*v*comb(d,m)*(y-u)**(d-m) for j in Z for u,d,v in Z[j] if d>=m and u<=y) for m in range(l,6)]
                short=max(short,Fr(sum(abs(v)*2**(m-l)*fac(m)//fac(m-l) for m,v in enumerate(a,l)),G))
    else:short=Fr(avg,(k-1)**(l+1))
    return Fr(scale,4*W)*(Fr(2*(norm(g)+norm(S[-1])),k**(l+1))+Fr(avg,(k+1)**(l+1))+short)
def totalders(n,l):
    d={3:[0,6,6,1],4:[0,24,36,12,1],5:[0,120,240,120,20,1]}[l]
    u=4*sum(f*Fr(22,7)**j*H5[j] for j,f in enumerate(d) if j)
    lo=max(1,7*(n+1)//22-1)
    return Fr(u*(n+1),n**l*W)+sum(der[k,l] for k in range(lo,n+2))
def allgrid():
    global der
    der={(k,l):rowder(k,l) for l in (3,4,5) for k in range(1,CUT+2)}
    grid=[];R=[]
    for n in range(1,CUT):
        bound=totalders(n,5)+c1*totalders(n,4)+c2*totalders(n,3)
        d=5
        goal=3000000//isqrt(n**3)
        while bound*10**12>goal*20*d**5:d+=1
        rem=int(bound*10**12/(20*d**5))+1
        grid.append((n,d,rem,len(R)))
        R.extend([(n*d+l,d) for l in range(d+1)])
    print('grid',grid[:5],grid[-1],len(R),sum(e for n,d,e,j in grid),flush=True)
    return grid,R
def rownum(R):
    H=10**27
    out=[[0,0,0] for x in R]
    from bisect import bisect_left
    m1=sum(t[2]*(t[0]+3) for t in data)
    F=fac(13)
    assert all(F%(i*(i+1))==0 for i in range(1,13))
    for k in range(1,CUT+1):
        e=bisect_left(R,k,key=lambda v:v[0]//v[1])
        if e==len(R):break
        d,z=events(k)
        norm=4*fac(11)*W*G*d
        u=sorted(z);off=0
        a0=[0]*12;a1=[0]*13;a2=[0]*14
        for ind in range(e,len(R)):
            X,Y=R[ind]
            t=((X-k*Y)*44*P*H)//(Y*L)
            if t<u[0]*H:continue
            if t>u[-1]*H:
                out[ind][1]+=Q
                out[ind][2]+=((X-k*Y)*44*P*W-k*L*m1*Y)*Q//(Y*44*P*W)
                continue
            new=False
            while off<len(u) and u[off]*H<=t:
                a=u[off]
                for j,b in enumerate(z[a]):
                    if not b:continue
                    for l,aa,bb in ((j,a0,b),(j+1,a1,b*(F//(j+1))),(j+2,a2,b*(F//((j+1)*(j+2))))):
                        for v in range(l+1):aa[v]+=bb*comb(l,v)*(-a)**(l-v)
                off+=1
                new=True
            if new:
                b0=[x*H**(11-i) for i,x in enumerate(a0)]
                b1=[x*H**(12-i) for i,x in enumerate(a1)]
                b2=[x*H**(13-i) for i,x in enumerate(a2)]
            out[ind][0]+=horner(b0,t)*Q*44*P//(norm*L*H**11)
            out[ind][1]+=horner(b1,t)*Q//(norm*F*H**12)
            out[ind][2]+=horner(b2,t)*Q*L//(norm*44*P*F*H**13)
        if k%80==0:print('rows through',k,int(perf_counter()-clock),flush=True)
    return out

if __name__=='__main__':
    grid,R=allgrid()
    A=rownum(R)
    path.with_name('row14cache.json').write_text(json.dumps([grid,A]))
    print('rows done',len(A),int(perf_counter()-clock))
