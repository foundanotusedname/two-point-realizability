"""Reproduce the root and transfer-matrix experiments with assertions enabled."""
from pathlib import Path
import subprocess
import sys
import numpy
import scipy

base = Path(__file__).resolve().parent
log = [f"Python {sys.version.split()[0]}  NumPy {numpy.__version__}  SciPy {scipy.__version__}"]
for name in ("radial_c2.py", "gibbs_c.py"):
    process = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(base / name)],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
    if process.returncode or not process.stdout.strip().endswith("OK"):
        raise SystemExit(process.stdout or f"{name} failed")
    log.extend([name, process.stdout.rstrip(), f"exit code {process.returncode}"])
(base / "verify.log").write_text("\n".join(log) + "\n", encoding="utf8", newline="\n")
print("\n".join(log))
