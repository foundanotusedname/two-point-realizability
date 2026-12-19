"""Second evaluation of the cross-row terms, on a different Abel grid.
Run after radial.py mesh. Only requires Python's standard library.
"""
from independent import *
K=40000
S=44*P*K
J=200
M=22*K//7+12
# Exact integer logarithms of a short list of rational arguments by a
# rapidly converging atanh after powers of two range reduction.
def atanh2(n,d,count):
    u=n*S//d
    w=u*u//S
    total=0
    for j in range(1,2*count,2):
        total+=u//j
        u=u*w//S
    return 2*total
lg2=atanh2(1,3,70)
logs=[atanh2(i,2048+i,70) for i in range(1024)]
def logint(n):
    k=n.bit_length()-S.bit_length()
    a,b=n<<max(0,-k),S<<max(0,k)
    if a<b:
        k-=1
        a*=2
    i=a*1024//b
    assert 1024<=i<2048 and -8<=k<=3
    return k*lg2+logs[i-1024]+atanh2(a*1024-b*i,a*1024+b*i,9)
def table():
    knots=[(S+i*(p-P)*K,c) for i,c in enumerate(diff(marg,6)) if c]
    den=60*W*((p-P)*K)**6
    G=[0]*M
    # J_m = integral_t^a (a-u)^m du/sqrt(u^2-t^2)
    for j in range(J-3,M):
        t=j*(S//K)
        lt=logint(t)
        total=0
        for a,c in knots:
            if a<=t: continue
            delta=a*a-t*t
            v=isqrt(delta)
            old=logint(a+v)-lt
            y=a*old-v*S
            for m in (2,3,4,5):
                old,y=y,((2*m-1)*a*y-(m-1)*delta*old)//m
            total+=c*y
        G[j]=total*Q//den
        if j%25000==0: print("Abel",j,flush=True)
    assert min(G)>=-2 and max(G)<5*Q
    return G
# Newton forward differences at i-2 to polynomial in s on [i,i+1].
def coefficients(samples):
    a=samples
    b=[1]
    out=[0]*6
    for l in range(6):
        for j,x in enumerate(b):
            out[j]+=x*a[0]*(120//fac(l))
        b=[x+(2-l)*y for x,y in zip([0]+b,b+[0])]
        a=[v-u for u,v in zip(a,a[1:])]
    return out
def integrate(g):
    # Tail integrals run from the left endpoint i of each cell.
    Z=10**35
    L=lcm(*range(1,19))
    ret=[(0,0,0)]*M
    u=v=0
    for i in range(M-5,J-1,-1):
        pol=coefficients(g[i-2:i+4])
        x=y=0
        for l in range(13):
            block=sum(val*(L//(l+d+1)) for d,val in enumerate(pol))
            x=i*x+(-1)**l*(l+1)*block
            y=i*y+(-1)**l*C(l+2,2)*block
        u+=Z*x//(120*L*i**14)
        v+=Z*y//(120*L*i**15)
        ret[i]=(g[i],i*u//Z,i*(u-i*v)//Z)
    return [None if i<J or i>=M-7 else
            tuple(coefficients(list(t)) for t in zip(*ret[i-2:i+4])) for i in range(M)]
def values(grid):
    out=[]
    # Evaluate each polynomial at the exact rational point p*k*K/(P*r)
    # rounded down to a dyadic with 108 fractional bits.
    for count,(a,b) in enumerate(mesh()):
        X=Y=Z=0
        step=p*b*K<<108
        den=P*a
        for k in range(1,a//b+1):
            i,s=divmod(k*step//den,1<<108)
            for l,(t0,t1,t2,t3,t4,t5) in enumerate(grid[i]):
                t=t4+((s*t5)>>108)
                t=t3+((s*t)>>108)
                t=t2+((s*t)>>108)
                t=t1+((s*t)>>108)
                t=t0+((s*t)>>108)
                if l==0: X+=t
                elif l==1: Y+=t
                else: Z+=t
        out.append([X//120,Y*a//(b*120),Z*a*a//(b*b*120)])
        if count%10000==0:print("cross rows",count,flush=True)
    return out
if __name__=="__main__":
    g=table()
    print("G(1), scaled",g[K],flush=True)
    pol=integrate(g)
    store("abel_nodes.json",values(pol))
    print("cross complete")
