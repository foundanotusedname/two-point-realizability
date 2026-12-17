"""Exact combinatorics for the signed quartet construction.
No remote data and no sampling of a hidden infinite matching law.
"""
from itertools import product
from collections import Counter
from fractions import Fraction as F

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def vec(d,i):return tuple(int(j==i) for j in range(d))

def local(d,h):
    x=(0,)*d
    e=vec(d,0)
    sites=[x,e,h,add(h,e)]
    assert len(set(sites))==4
    windows=[{add(q,a) for a in product([0,1],repeat=d)} for q in sites]
    mustA=(windows[0]&windows[1])-(windows[2]|windows[3])
    mustB=(windows[2]&windows[3])-(windows[0]|windows[1])
    assert mustA and mustB
    p,q=min(mustA),min(mustB)
    assert all((p in w)==(i<2) and (q in w)==(i>=2) for i,w in enumerate(windows))
    old=[(x,e),(h,add(h,e))]
    new=[(x,h),(e,add(h,e))]
    def profile(pairs):
        return Counter(sub(a,b) for i,j in pairs for a,b in [(i,j),(j,i)])
    assert profile(old)[e]==2 and profile(new)[h]==2

def exact():
    n=0
    for d in range(2,6):
        for h in product(range(-2,3),repeat=d):
            if any(h) and h not in (vec(d,0),tuple(-x for x in vec(d,0))):
                local(d,h)
                n+=1
    print("short-edge switches, exact",n)
    # Actual signed autocorrelation of a finite collection, checked against
    # predicted directed inflow with reflected middle positions.
    M=Counter()
    for v in product(range(-9,10),repeat=2):
        if max(map(abs,v))<6:continue
        for u in product(range(-4,5),repeat=2):
            e=(1,0)
            if len({(0,0),v,u,add(u,e)})<4:continue
            if (13*v[0]+11*v[1]+u[0]-u[1])%31:continue
            weight=F(3+abs(v[0]),7+abs(u[1]))
            M[v,u]+=weight
            M[v,sub(sub(v,e),u)]+=weight
    W=Counter()
    incoming=Counter()
    actual=Counter()
    predicted=Counter()
    for (v,u),t in M.items():
        assert t==M[v,sub(sub(v,e),u)]
        W[v]+=t
        incoming[u]+=2*t
        incoming[add(u,e)]+=2*t
        group={(0,0):1,v:1,u:-1,add(u,e):-1}
        assert len(group)==4
        for x,a in group.items():
            for y,b in group.items():actual[sub(x,y)]+=t*a*b
    for z in set(W)|set(incoming)|{e}:
        c=incoming[z]-W[z]-(sum(W.values()) if z==e else 0)
        predicted[(0,0)]+=2*c
        predicted[z]-=c
        predicted[tuple(-i for i in z)]-=c
    assert all(actual[z]==predicted[z] for z in set(actual)|set(predicted))
    assert sum(actual.values())==0 and actual[0,0]==4*sum(M.values())
    print('signed quartet table, exact',len(M),'autocorrelation entries',len(actual))

if __name__=="__main__":
    exact()
    print("OK")
