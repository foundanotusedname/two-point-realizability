"""Independent spline jumps, smoothness bounds and mesh reconstruction."""
from independent import *
js=sorted({r[1] for r in data if r[1]>=0})
def spline(j):
    # On y>=0 only positive, simple knots occur in the LEFT truncated powers.
    knots=[2*max(0,i-5) for i in range(j,j+7)]
    left={t:F(6,prod(t-u for u in knots if u!=t)) for t in knots if t}
    assert sum(c*t**6 for t,c in left.items())==6
    z={(t,5):w for t,w in left.items()}
    for m in range(6):
        z[0,m]=sum(w*C(5,m)*t**(5-m)*(-1)**m for t,w in left.items())
    return [(u,m,v) for (u,m),v in z.items() if v]
B={j:spline(j) for j in js}
@cache
def weights(k):
    center=[0]*39
    side={j:[0]*39 for j in [-1]+js}
    for i,j,res,w,a,b,c,d,*v in data:
        cov=0
        if k<=12:
            cov=v[k-1]+max(5-k,0)*((a+(-1)**k*b)//5)+max(10-k,0)*((c+(-1)**k*d)//10)
        assert min(res+w+cov,res+w-cov)>=0 and a%5==b%5==c%10==d%10==0
        center[i]+=res+w+cov
        side[j][i]+=res+w-cov
    return center,side
def zero_lag(side,l):
    top=0
    for u in range(0,40,2):
        bound=0
        for m in range(l,6):
            coef=sum(sum(side[j])*w*C(d,m)*(u-a)**(d-m) for j in js for a,d,w in B[j] if d>=m and a<=u)
            bound+=abs(coef)*2**(m-l)*F(fac(m),fac(m-l))
        top=max(top,bound)
    return top
@cache
def norms(k,l):
    norm=lambda a:max(map(abs,diff(a,l)))
    center,side=weights(k)
    return (2*(norm(center)+norm(side[-1])),sum(norm(side[j]) for j in js),zero_lag(side,l) if k==1 else None)
def horizontal(k,l):
    u,v,w=norms(min(k,13),l)
    return F(21**(l+1),4*W)*(F(u,k**(l+1))+F(v,(k+1)**(l+1))+(w if k==1 else F(v,(k-1)**(l+1))))
def vertical(l):
    # Unsigned Lah numbers.
    return 4*sum(F(fac(l)*C(l-1,j-1),fac(j))*F(22,7)**j*max(map(abs,diff(marg,j)))*21**(j+1)/W for j in range(1,l+1))
def build():
    partial={}
    for l in range(3,6):
        partial[l]=[F(0)]
        for k in range(1,521):partial[l].append(partial[l][-1]+horizontal(k,l))
    bounds=[]
    for n in range(1,520):
        lo=max(1,(n+1)*7//22-1)
        total=sum(c*(partial[l][n+1]-partial[l][lo-1]+(n+1)*vertical(l)/n**l) for l,c in [(3,lam),(4,beta),(5,1)])
        target=3000000//isqrt(n**3)
        scaled=total*10**12/20
        d=5
        while d**5*target<scaled:d+=1
        bounds.append([n,d,1+scaled//(d**5)])
    print(bounds[:5],bounds[-1],sum(d+1 for n,d,r in bounds),sum(r for n,d,r in bounds))
    assert bounds[0][1]==491 and sum(x[1]+1 for x in bounds)==47509
    store('mesh.json',bounds)
if __name__=='__main__':build()
