"""Read-only verification. Plain Python 3.10+, -B. Run from the workspace root."""
from pathlib import Path
import hashlib,subprocess,sys,re
root=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError('Run without -O')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify(tag,expected=None):
    p=root/(tag+'.sha256')
    h=sha(p)
    if expected:assert h==expected
    seen=set()
    for line in p.read_text(encoding='utf-8-sig').splitlines():
        x,n=line.split('  ',1)
        f=(root/n).resolve()
        assert f.is_relative_to(root) and f not in seen and sha(f)==x,n
        seen.add(f)
    print(tag,'verified',len(seen),'files, manifest',h,flush=True)
    return h
def execfile(*parts):
    proc=subprocess.run([sys.executable,'-B',*parts],cwd=root.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=proc.stdout.decode('utf-8','replace').replace('\r','')
    print(out,flush=True)
    proc.check_returncode()
    return out
def strip(s):
    return [re.sub(r'^(cross table .*|G nodes \d+|rows through \d+|cross \d+|integrated G table complete|Done\. Wall seconds) \d+$',r'\1',x)
            for x in s.splitlines() if x and not x.startswith('py -3 -B ') and x!='exit 0']
if __name__=='__main__':
    verify('A12','39f2e4c32331b91ff420eb2afad44a8dcafe3b1d492c4bddb95297aaea9dcab8')
    verify('A13','94b904fd472e7a1127aef4e3fe30d603d2644086902b5a0e8c41810dac54f2ac')
    h=verify('A14')
    if '--hashes' in sys.argv:sys.exit(0)
    for name in ('algebra14','volterra13','params14','bound14'):
        execfile('TwoPoint_A/experiments/'+name+'.py')
    if '--lean' in sys.argv:
        fname='TwoPoint_A/TwoPoint/EndpointA14.lean'
        text=(root.parent/fname).read_text(encoding='utf-8-sig')
        assert not re.search(r'\b(axiom|sorry|admit|native_decide)\b',text)
        out=execfile('lean_step.py',fname)
        assert not any(x in out for x in ['sorryAx','error:','warning:'])
        theorems=set(re.findall(r'(?m)^theorem (\w+)',text))
        names=re.findall(r"'TP\.EndpointA14\.(\w+)' depends on axioms: \[([^\]]*)\]",out)
        assert {x for x,_ in names}==theorems and len(names)==len(theorems)==8
        assert all(set(s.split(', '))<={'propext','Quot.sound','Classical.choice'} for _,s in names)
    if '--quick' not in sys.argv:
        out=execfile('TwoPoint_A/experiments/certA14.py')
        assert strip(out)==strip((root/'A14.log').read_text(encoding='utf-8-sig'))
        print('Full integer check matched recorded output (timings ignored).')
    verify('A14',h)
    print('Checks passed.')
