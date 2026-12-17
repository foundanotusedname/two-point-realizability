"""Exact finite checks. No floating-point evaluation of the irrational example."""
from itertools import product
from fractions import Fraction as F
from math import isqrt
from random import Random
from collections import Counter

def face(e):
    x,y,i=e
    return ((x,y),(x,y-1)) if i==0 else ((x-1,y),(x,y))

def boundary(a):
    b=Counter()
    for x,y in a:
        b[x,y,0]+=1
        b[x,y,1]+=1
        b[x-1,y,0]-=1
        b[x,y-1,1]-=1
    return {e:k for e,k in b.items() if k}

def exact_edges():
    A=set(product(range(3),range(4)))
    B=set(product(range(3,6),range(4)))
    U,V=map(boundary,(A,B))
    assert len(U)==len(V)==14 and sum(U[e]*V.get(e,0) for e in U)==-4
    assert len(boundary(A|B))==20
    edges=sorted(set(U)|set(V))
    for D in (3,5,7):
        cross=var=0
        for e,f in product(edges,repeat=2):
            names=sorted(set(face(e))|set(face(f)))
            a,b=map(names.index,face(e))
            c,d=map(names.index,face(f))
            r=e[0] if e[2]==0 else 0
            s=f[0] if f[2]==0 else 0
            vals=Counter(((z[a]-z[b]+r)%D,(z[c]-z[d]+s)%D) for z in product(range(D),repeat=len(names)))
            if e!=f:assert len(vals)==D*D and len(set(vals.values()))==1
            moment=F(sum(n*(2*i+1-D)*(2*j+1-D) for (i,j),n in vals.items()),4*D**(len(names)+2))
            assert moment==(F(D*D-1,12*D*D) if e==f else 0)
            var+=U.get(e,0)*U.get(f,0)*moment
            cross+=U.get(e,0)*V.get(f,0)*moment
        assert var==14*F(D*D-1,12*D*D)
        assert cross==-4*F(D*D-1,12*D*D)
        print("mask order, ordered pairs, variance, covariance",D,len(edges)**2,var,cross)

def irrational():
    # phi=sqrt(2)-1.  Each raw edge is a*phi+b/D, where a>=0.
    # floor(a*sqrt(2)*2D) computed by isqrt suffices to reduce mod 1.
    rng=Random(170420)
    D=101
    for n in (8,12,19,37):
        A=set(product(range(1,n+1),range(1,n+1)))
        B={(x+n,y) for x,y in A}
        UA,UB,UAB=map(boundary,(A,B,A|B))
        faces=sorted({z for e in set(UA)|set(UB) for z in face(e)})
        counts=[]
        for _ in range(128):
            w={z:rng.randrange(D) for z in faces}
            def calculate(C,H):
                coeff=0
                rational=0
                for e,sign in H.items():
                    i,j=face(e)
                    a=e[0] if e[2]==0 else 0
                    b=w[i]-w[j]
                    shift=(isqrt(2*(2*D*a)**2)-2*D*a+2*b+D)//(2*D)
                    coeff+=sign*a
                    rational+=sign*(b-D*shift)
                assert coeff==len(C) and rational%D==0
                k=-rational//D
                assert 0<=k<=len(C)
                return k
            x,y,z=calculate(A,UA),calculate(B,UB),calculate(A|B,UAB)
            assert x+y==z
            counts.append(x)
        print("sqrt(2)-1 side trials count range",n,len(counts),min(counts),max(counts))

def folding():
    for n in range(2,18):
        mass=Counter()
        for x in product(range(1-n,n),repeat=2):
            w=F((n-abs(x[0]))*(n-abs(x[1])),n*n)
            mass[x[0]%n,x[1]%n]+=w
            assert 1-w*w+w*(1-w)<=3*(1-w)
        assert len(mass)==n*n and all(z==1 for z in mass.values())
    print("folding exact n=2..17")
if __name__=="__main__":
    exact_edges()
    irrational()
    folding()
    print("OK")
