import numpy as np
from fractions import Fraction as F
from math import comb,factorial as fac
import json,sys
from pathlib import Path
def pack(path):
    z=np.load(path)
    print(path,z['dl'],z['alpha'],z['near'])
    T=10**16
    data=[]
    for u,(i,j) in enumerate(zip(z['i'],z['j'])):
        fixed=round(float(z['w0'][u])*T)
        b=[int(round(T*float(x))) for x in (z['q'][0,:,u]-z['q'][1,:,u])]
        block=[int(round(T*float(x)/10)) for x in z['b'][:,u]]
        assert min([0,*block])>=-10000
        block=[10*max(x,0) for x in block]
        w=max(0,round(T*float(z['w'][u])),sum(block)+2*sum(abs(c) for c in b))
        if w or fixed:data.append([int(i),int(j),fixed,w,*block,*b])
    print('mass',sum(t[2]+t[3] for t in data),len(data))
    with open('trial_'+Path(path).stem+'.json','w') as f:
        f.write('[\n'+',\n'.join(map(str,data))+'\n]\n')
for p in sys.argv[1:]:pack(p)
