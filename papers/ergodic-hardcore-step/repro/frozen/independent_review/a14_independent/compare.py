"""Localize any discrepancies between the frozen computation and the independent one.
Use after replay.py and enclose.py. The first two modes build the comparison arrays.
"""
from independent import *
import contextlib, csv
src=base/'frozen_inputs'
for filename,checksum in get('sources.json').items():
    if filename.startswith('experiments/'):
        assert hashlib.sha256((src/Path(filename).name).read_bytes()).hexdigest()==checksum
sys.path.insert(0,str(src))
import row14 as original
import check14 as original_check
import grid14 as original_grid
def produce(mode):
    grid,rs=original.allgrid()
    assert [list(g[:3]) for g in grid]==get("mesh.json") and rs==mesh()
    if mode=='x':
        table=original_grid.cumulative(original_grid.tabulate())
        result=[]
        for i,(x,y) in enumerate(rs):
            result.append(original_grid.crossnum(x,y,table))
            if i%10000==0:print(i,flush=True)
    elif mode=='r':
        result=original.rownum(rs)
    else:raise ValueError(mode)
    store('original_'+mode+'.json',result)
def compare():
    import enclose
    orig_r,orig_x=get('original_r.json'),get('original_x.json')
    here_r,here_x=get('same_nodes.json'),get('abel_nodes.json')
    grid=get('mesh.json')
    for j in js:
        lhs={(u,m):v for u,m,v in B[j]}
        rhs={(u,m):F(v,original.G) for u,m,v in original.Z[j]}
        assert lhs==rhs
    dr=[0,0,0]
    dx=[0,0,0]
    pos=0
    alldiff=[]
    cells=[]
    ticks=10**12
    origsum=indsum=0
    for n,d,rem in grid:
        p=[];q=[]
        for t in range(d+1):
            j=pos
            r=F(n*d+t,d)
            b=n+1
            a0=r+beta*(r*r-1)/2+lam*(r-1)**2*(r+2)/6
            def node(R,X):
                e,f,g=[l+m for l,m in zip(R[j],X[j])]
                return (a0-(e+beta*f+lam*g)/Q)*ticks
            u=node(orig_r,orig_x)
            v=node(here_r,here_x)
            p.append(int(u))
            q.append(int(v))
            for k in range(3):
                dr[k]=max(dr[k],abs(orig_r[j][k]-here_r[j][k]))
                dx[k]=max(dx[k],abs(orig_x[j][k]-here_x[j][k]))
                assert abs(orig_r[j][k]-here_r[j][k])<=r*402
                assert abs(orig_x[j][k]-here_x[j][k])<=(r**(k+1))*[2*10**13,4*10**10,4*10**10][k]+2
            if int(u)!=int(v):
                alldiff.append([n,t,d,int(u),int(v),float(u-v),int(node(here_r,orig_x)),int(node(orig_r,here_x))])
            pos+=1
        original_cells=[]
        independent_cells=[]
        for t in range(215 if n==1 else 0,d):
            orig=original_check.oninterval(p,t)
            assert orig==enclose.cell(p,t)
            rec=enclose.cell(q,t)
            assert rec==original_check.oninterval(q,t)
            original_cells.append(orig)
            independent_cells.append(rec)
        add=rem+3*enclose.allowance(n+1)
        u=max(original_cells)+add
        v=max(independent_cells)+add
        origsum+=u
        indsum+=v
        if u!=v:cells.append([n,u,v,original_cells.index(u-add),independent_cells.index(v-add)])
    assert pos==len(orig_r)==len(orig_x)==len(here_x)==len(here_r)==47509
    print('total',origsum,indsum)
    print('max absolute differences in 1e-27 (row, cross)',dr,dx)
    print('changed truncated nodes',len(alldiff))
    print('changed rings [n,original,new,original_cell,new_cell]',cells)
    for i in cells:print(i[0], [a for a in alldiff if a[0]==i[0]])
    with (base/'node_delta.csv').open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f)
        w.writerow('n t d frozen independent raw_diff_ticks independent_row_only independent_cross_only'.split())
        w.writerows(alldiff)
    assert origsum==165494752 and indsum==165494750
    print("PASS")
if __name__=='__main__':
    if len(sys.argv)>1:produce(sys.argv[1])
    else:
        from radial import js,B
        with (base/'comparison.txt').open('w',encoding='ascii') as f,contextlib.redirect_stdout(f):
            compare()
        print((base/'comparison.txt').read_text(encoding='ascii'))
