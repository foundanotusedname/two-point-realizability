"""Read-only audit. Does not use the discovery LP or any external packages."""
from pathlib import Path
from hashlib import sha256
import subprocess,sys,re
if not __debug__: raise RuntimeError('run without -O')
root=Path(__file__).resolve().parent
def verify(tag,ref,count):
    f=root/(tag+'.sha256')
    h=sha256(f.read_bytes()).hexdigest()
    assert not ref or ref==h
    seen=set()
    for line in f.read_text(encoding='utf-8-sig').splitlines():
        d,n=line.split('  ',1)
        p=(root/n).resolve()
        assert p.is_relative_to(root) and p not in seen and d==sha256(p.read_bytes()).hexdigest(),n
        seen.add(p)
    assert len(seen)==count
    print(tag,len(seen),h,flush=True)
    return h
verify('A11','c2cc27b623628c61528970c5c997eae59c8d54db32cdb50228b3e90920b3606a',27)
h=verify('A12',None,10)
if '--hashes' not in sys.argv:
    for name in ['basis','cert']:
        path='TwoPoint_A/experiments/'+name+'A12.py'
        p=subprocess.run([sys.executable,'-B',path],cwd=root.parent,text=True,stdout=subprocess.PIPE)
        print(p.stdout,flush=True)
        p.check_returncode()
        if name=='cert':
            def norm(s):
                return [re.sub(r'^(cross table .*|rows [0-9]+) [0-9]+$',r'\1',x)
                        for x in s.splitlines() if x and not x.startswith('duration ')]
            assert norm('py -3 -B '+path+'\n'+p.stdout+'exit 0')==norm((root/'A12.log').read_text(encoding='utf-8-sig'))
    verify('A12',h,10)
    print('Both scripts passed, log matched excluding timing.')
