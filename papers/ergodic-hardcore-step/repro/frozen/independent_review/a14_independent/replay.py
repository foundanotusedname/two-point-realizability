"""Read only allowlisted members. No stored run outputs are used."""
from pathlib import Path
import hashlib, json, sys, subprocess, zipfile, runpy, contextlib
if not __debug__: raise RuntimeError("asserts required")
root = Path(__file__).resolve().parent
src = root.parents[1] / 'TwoPoint_A' / 'A14-review.zip'
sha = lambda b: hashlib.sha256(b).hexdigest()
pack = sha(src.read_bytes())
assert pack=='08fce7889b058129a8ba0bf0b97c4d818d6559b4b423e516fe09b1d7e28017b1'
dest = root / 'frozen_inputs'
dest.mkdir(exist_ok=True)
scripts='mixA14.json certA14.py grid14.py params14.py row14.py bound14.py check14.py algebra14.py volterra13.py'.split()
docs='PLANE_A14.md TABLE_A14.md TAIL_A14.md MOMENT_A13.md VOLTERRA_A13.md PLANE_A12.md BOUNDS_A12.md TwoPoint/EndpointA14.lean TwoPoint/Law.lean'.split()
hashes={'zip':pack}
with zipfile.ZipFile(src) as z:
    assert len(z.namelist())==len(set(z.namelist()))
    listed={}
    for year in [12,13,14]:
        for row in z.read(f'TwoPoint_A/A{year}.sha256').decode('utf-8-sig').splitlines():
            h,name=row.split()
            listed[name.removeprefix('TwoPoint_A/')]=h
    for name in ['experiments/'+a for a in scripts]+docs:
        buf=z.read('TwoPoint_A/'+name)
        hashes[name]=sha(buf)
        if name in listed: assert hashes[name]==listed[name],name
        else: print('no separate manifest entry',name)
        if name.startswith('experiments/'): (dest/name.split('/')[-1]).write_bytes(buf)
(root/'sources.json').write_text(json.dumps(hashes,indent=2),encoding='utf8')
with (root/'replay.txt').open('w',encoding='utf8') as log:
    print(sys.version,pack,file=log,flush=True)
    for program in ('volterra13.py','algebra14.py','certA14.py'):
        print('Running',program,flush=True)
        print(program,file=log,flush=True)
        subprocess.run([sys.executable,'-E','-B','-u',program],cwd=dest,stdout=log,stderr=subprocess.STDOUT,check=True)
        print('exit 0',file=log,flush=True)
print('replay passed')
