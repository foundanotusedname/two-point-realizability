"""Exact finite stress checks for the critical-radius proof, no CAS or network."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

O = (0, 0)
E = (1, 0)

def check(cond, tag):
    if not cond:
        raise ValueError(tag)

def norm(p): return abs(p[0])+abs(p[1])
def diff(x,y): return (x[0]-y[0],x[1]-y[1])
def neg(x): return (-x[0],-x[1])
def det(x,y):return x[0]*y[1]-x[1]*y[0]

def segment(x,y):
    check(x[0]==y[0] or x[1]==y[1],(x,y))
    l=norm(diff(x,y))
    if not l:return []
    s,t=diff(y,x)
    return [(x[0]+(s//l)*i,x[1]+(t//l)*i) for i in range(1,l+1)]

def through(points):
    seq=[points[0]]
    for a,b in zip(points,points[1:]):seq.extend(segment(a,b))
    return seq

def outer(h):
    s,t=h
    if t!=0:return through([E,(1,t),h])
    if s>0:return through([E,h])
    return through([E,(1,1),(s,1),h])

def inner(a,z):
    b=(-a[1],a[0])
    s,t=det(z,b),det(a,z)
    mid=[(s,1),(1-s,1)] if t==0 else [(-1,t),(-1,-t)]
    seq=through([(s,t)]+mid+[(1-s,-t)])
    return [(u*a[0]+v*b[0],u*a[1]+v*b[1]) for u,v in seq]

def rectangle(c,a,x,y):
    # Multiplying actual spin assignments rather than a second difference.
    check(len({O,a,x,y})==4 and (det(a,x)!=0 or det(a,y)!=0),'forbidden')
    check(norm(a)==norm(diff(y,x))==1,'wrong edge')
    for u,s in [(O,1),(a,-1)]:
        for v,t in [(x,1),(y,-1)]:
            c[diff(u,v)]+=s*t
            c[diff(v,u)]+=s*t

def routes(r=12):
    count=used=0
    for h in product(range(-r,r+1),repeat=2):
        if h==O:continue
        p=outer(h)
        n=norm(h)
        check(O not in p and len(p)-1<=4*n and p[0]==E and p[-1]==h,h)
        c=Counter()
        for prev,z in zip(p,p[1:]):
            a=diff(z,prev)
            v=inner(a,z)
            check(v[0]==z and v[-1]==diff(a,z) and len(v)-1<=13*n,(h,z))
            for x,y in zip(v,v[1:]):
                rectangle(c,a,x,y)
                used+=1
        target=Counter([h,neg(h)])
        target.subtract([E,neg(E)])
        for lag in set(c)|set(target):check(c[lag]==2*target[lag],(h,lag,c,target))
        count+=1
    print('NN outer destinations',count,'ordered four-site templates',used,'all lags and path constraints exact')

def cores():
    laws=0
    for k in range(4,36,2):
        for u in range(2-k,k-1):
            o=u%2
            mean=Counter()
            for b in (0,o):
                n=(k+u+o)//2-b
                check(0<=n<=k, (k,u,b))
                for start in range(k):
                    signs=[2*int((x-start)%k<n)-1 for x in range(k)]
                    check(sum(signs)+2*b-o==u, 'load')
                    for i,t in enumerate(signs):mean[i]+=t
                    mean[k]+=2*b-o
            check(mean[k]==0 and all(mean[x]==2*u for x in range(k)),'mean')
            laws+=1
    print('even cores, all integral and half-integral charges within margin',laws,'conditional laws OK')

def auxiliary():
    tests=0
    for n in range(3,12):
        for breaks in range(1<<(n-1)):
            x=[0]+[i for i in range(1,n) if breaks>>(i-1)&1]+[n]
            sizes=[b-a for a,b in zip(x,x[1:])]
            if 2*max(sizes)>=n:continue
            cells=[{j for j in range(2*a,2*b)} for a,b in zip(x,x[1:])]
            means=[0]*len(sizes)
            for w,cell in enumerate(cells):
                nums=[len(cell & {(j+n)%(2*n) for j in other}) for other in cells]
                weights=[F(n*c,2*sizes[w]) for c in nums]
                check(weights[w]==0 and sum(weights)==n,'conservation')
                for i,t in enumerate(weights):means[i]+=t*F(sizes[w],n)
            check(means==sizes,'marginal')
            tests+=1
    print('auxiliary ordered partitions of integer parent size 3..11',tests,'half-turn rule OK')

def affine():
    # A rational triangle with no rotational integration. Coordinates chosen
    # to compute each barycentric function directly: (1,0),(-1,1),(-1,-1).
    for m in (10,17,37,64,113):
        z=[O]+[(F(k,m)+F(1 if k%2 else -1,2*m**5),F((k%3)-1,2*m**5)) for k in range(1,m)]+[E]
        def proj(k):
            x,y=map(F,z[k])
            return [(z[k],F(1)),(E,-(1+x)/2),((-1,1),-(1-x+2*y)/4),((-1,-1),-(1-x-2*y)/4)]
        total=0
        for k in range(m):
            q=Counter()
            coeff=[1,-2,1] if k<m-1 else [1]
            for j,mul in enumerate(coeff):
                for a,v in proj(k+j):q[a]+=v*mul
            check(q[z[k]]==1 and sum(q.values())==0,'mass')
            for d in range(2):check(sum(c*a[d] for a,c in q.items())==0,'dipole')
            signed=cost=0
            for a,c in q.items():
                for b,d in q.items():
                    v=c*d*sum(u*u for u in diff(a,b))
                    signed+=v;cost+=abs(v)
            check(signed==0,'quadratic cutoff')
            total+=cost
        check(m*total<40,(m,total))
        print('rational path m',m,'m times absolute energy',total)

if __name__=='__main__':
    routes();cores();auxiliary();affine()

