"""Exhaustive small-rank checks for the root lemma."""
from itertools import combinations, product


def roots(n):
    vs=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    def diff(x,y):return tuple(a-b for a,b in zip(x,y))
    rr={diff(v,w) for v,w in product(vs,repeat=2)}
    zero=(0,)*n
    non=sorted(rr-{zero})
    cliques=0
    for r in range(1,n+1):
        for a in combinations(non,r):
            if any(diff(x,y) not in rr for x,y in combinations(a,2)):continue
            cliques+=1
            assert any(all(diff(v,tuple(s*i for i in x)) in vs for x in a)
                       for v,s in product(vs,(1,-1)))
            assert len(a)+1<=n
    print(f"N={n} compatible_nonempty_root_sets={cliques}")


if __name__ == "__main__":
    for n in (3, 4, 5):
        roots(n)
    print("OK")
