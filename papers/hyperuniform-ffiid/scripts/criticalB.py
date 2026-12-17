"""Exact stress tests of the rounding and variance formulas."""
from fractions import Fraction as F
from itertools import product
from math import prod

def main():
    cases=0
    for D in range(2,51):
        for x,y in product(range(1,D),repeat=2):
            a,b=min(D-x,y),min(x,D-y)
            atom=[(x+a,y-a,b),(x-b,y+b,a)]
            assert all(0<=i<=D and 0<=j<=D and i+j==x+y and i*j*(D-i)*(D-j)==0 for i,j,_ in atom)
            assert sum(i*p for i,j,p in atom)==x*(a+b)
            assert sum(j*p for i,j,p in atom)==y*(a+b)
            assert sum(i*j*p for i,j,p in atom)==(x*y-a*b)*(a+b)
            cases+=1
    print('rounding exact cases',cases)
    for t in (F(0),F(1,100),F(1,2),F(99,100),F(1)):
        for L in range(1,16):
            def cov(i,j):
                if i==j:return F(1,4)
                if i[0]==j[0] and abs(i[1]-j[1])==1:return -(1-t)/8
                if i[1]==j[1] and abs(i[0]-j[0])==1:return -t/8
                return 0
            Q=list(product(range(L),repeat=2))
            assert sum(cov(i,j) for i in Q for j in Q)==F(L,4)
    print('direct covariance sum variance L/4, 75 cases')
    for d,q,n in product(range(1,7),range(2,11),range(4,15)):
        for a in range(1,q):
            rem=[a*prod(size)%q for size in product([n,n+1],repeat=d)]
            assert (1<<d)*max(min(x,q-x) for x in rem)>=min(a,q-a)
    print('torus lower bound, dimensions 1..6')
    print('OK')

if __name__=='__main__':main()
