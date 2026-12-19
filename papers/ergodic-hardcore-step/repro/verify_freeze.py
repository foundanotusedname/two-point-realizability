"""Pin the complete review archive and compare each member with its extracted copy."""
from hashlib import sha256
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent
FROZEN = ROOT / "frozen"
ARCHIVE = ROOT / "A14-review.zip"
SHA = "08fce7889b058129a8ba0bf0b97c4d818d6559b4b423e516fe09b1d7e28017b1"
if sha256(ARCHIVE.read_bytes()).hexdigest() != SHA:
    raise SystemExit("Archive digest mismatch")
print(ARCHIVE.name, SHA)
with zipfile.ZipFile(ARCHIVE) as z:
    names = z.namelist()
    if len(names) != 49 or len(set(names)) != 49:
        raise SystemExit("Unexpected archive inventory")
    for n in sorted(names):
        target = (FROZEN / n).resolve()
        if not target.is_relative_to(FROZEN) or z.read(n) != target.read_bytes():
            raise SystemExit("Member mismatch: " + n)
print("All 49 members match the extracted files byte for byte.")
for filename in ("A14.sha256", "experiments/mixA14.json"):
    print(filename, sha256((FROZEN / "TwoPoint_A" / filename).read_bytes()).hexdigest())
