"""Exact row evaluation without rounding the argument.
Form the second primitive directly via derivatives of one order higher
than the degrees of the compact splines, then differentiate it twice.
"""
from radial import *
from bisect import bisect_left
from concurrent.futures import ProcessPoolExecutor
Gden=lcm(*(v.denominator for series in B.values() for _,_,v in series),5)
@cache
def grouped(kk):
    center,side=weights(kk)
    dic=defaultdict(int)
    for j in js:
        for a,m,c in B[j]:
            w=int(c*Gden)*fac(m)
            for t,v in enumerate(diff(side[j],6)):
                if v: dic[t,a,m]+=v*w
    return [(t,a,m,v) for (t,a,m),v in dic.items() if v]
def jumps(k):
    # coefficients of divided powers of J(X); denominators include 13!
    left,right=k-1,k+1
    u=lcm(k,max(1,left),right)**6
    center,side=weights(min(k,13))
    events=defaultdict(lambda:defaultdict(int))
    scale=u//k**6
    for i,w in enumerate(diff(center,6)):
        if w:events[k*i][7]+=scale*2*w*Gden
    for i,w in enumerate(diff(side[-1],6)):
        if w:
            events[k*i-5][8]+=w*scale*(Gden//5)
            events[k*i+5][8]-=w*scale*(Gden//5)
    if k==1:
        for j in js:
            for a,m,c in B[j]:
                events[a][m+2]+=int(c*Gden)*fac(m)*sum(side[j])*u
    for t,a,m,v in grouped(min(k,13)):
        if left:events[left*t+a][m+8]+=v*(u//left**6)
        events[right*t-a][m+8]-=v*(u//right**6)*(-1)**m
    return 4*W*u*Gden*fac(13),sorted((t,[(m,w*(fac(13)//fac(m))) for m,w in row.items() if w]) for t,row in events.items() if any(row.values()))
@cache
def radii():
    return mesh()
def part(pair):
    first,step=pair
    points=radii()
    lo=bisect_left(points,first,key=lambda r:r[0]//r[1])
    out=[[0,0,0] for j in range(lo,len(points))]
    mean=sum(i*w for i,w in enumerate(marg))+3*W
    hn,hd=h.numerator,h.denominator
    for k in range(first,521,step):
        low=bisect_left(points,k,key=lambda r:r[0]//r[1])
        den,ev=jumps(k)
        assert ev[0][0]>=0
        # expand polynomials at the origin. All operations in Python integers.
        poly=[0]*14
        idx=0
        for j in range(low,len(points)):
            a,b=points[j]
            N=(a-k*b)*hd
            D=b*hn
            while idx<len(ev) and ev[idx][0]*D<=N:
                t,terms=ev[idx]
                for m,w in terms:
                    for r in range(m,-1,-1):
                        poly[r]+=w*C(m,r)
                        w*=-t
                idx+=1
            if idx==0:continue
            dst=out[j-lo]
            if idx==len(ev):
                dst[1]+=Q
                dst[2]+=((a-k*b)*hd*W-k*mean*hn*b)*Q//(hd*W*b)
                continue
            # Homogeneous Horner on J and both derivatives (confluent).
            y=poly[13]
            u=v=0
            d=1
            for r in range(12,-1,-1):
                d*=D
                v=v*N+2*u
                u=u*N+y
                y=y*N+d*poly[r]
            common=den*d
            dst[0]+=v*D*D*Q*hd//(common*hn)
            dst[1]+=u*D*Q//common
            dst[2]+=y*Q*hn//(common*hd)
        # Include jumps beyond the last radius to test both affine moments.
        for t,terms in ev[idx:]:
            for m,w in terms:
                for r in range(m,-1,-1):
                    poly[r]+=w*C(m,r)
                    w*=-t
        assert not any(poly[2:]) and poly[1]==den and poly[0]*W==-k*mean*den
    print('checked lags',first,'mod',step,flush=True)
    return lo,out
if __name__=="__main__":
    step=8
    results=[[0,0,0] for _ in mesh()]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for low,values in pool.map(part,[(i,step) for i in range(1,step+1)]):
            for j,t in enumerate(values,low):
                for k,x in enumerate(t): results[j][k]+=x
    store('same_nodes.json',results)
    print('row check complete')
