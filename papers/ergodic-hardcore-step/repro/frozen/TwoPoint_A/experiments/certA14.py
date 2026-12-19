"""Recompute from the 274 integer records. No precomputed tables."""
import sys,hashlib
import subprocess,json
from grid14 import *
from params14 import params
from row14 import allgrid,rownum
from check14 import results
def cross(R):
    A=cumulative(tabulate())
    print('integrated G table complete',int(perf_counter()-clock),flush=True)
    X=[]
    for k,(x,y) in enumerate(R):
        X.append(crossnum(x,y,A))
        if k%10000==0:print('cross',k,int(perf_counter()-clock),flush=True)
    return X
def main():
    print('data',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    params()
    grid,R=allgrid()
    if '--serial' in sys.argv:
        X=cross(R)
        S=rownum(R)
    else:
        # Child writes a single JSON array to stdout. Emit progress separately.
        with subprocess.Popen([sys.executable,'-B',__file__,'--cross'],stdout=subprocess.PIPE) as p:
            S=rownum(R)
            raw,_=p.communicate()
            if p.returncode:raise RuntimeError('cross evaluation failed')
            head,body=raw.split(b'OUTPUT_JSON\n')
            print(head.decode('ascii').replace('\r',''),end='')
            X=json.loads(body)
    results(grid,S,X)
    print('Done. Wall seconds',int(perf_counter()-clock))
if __name__=='__main__':
    if '--cross' in sys.argv:
        Y=cross(allgrid()[1])
        sys.stdout.flush()
        sys.stdout.buffer.write(b'OUTPUT_JSON\n'+json.dumps(Y).encode('ascii'))
    else:main()
