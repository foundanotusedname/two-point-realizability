"""Run the three independent arithmetic checks and save their output."""
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent
output = []
for file in ("stepA.py", "fps.py", "strictA.py"):
    result = subprocess.run([sys.executable, "-X", "utf8", "-B", str(base/file)],
                            cwd=base, encoding="utf8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    block = f"{file} (exit {result.returncode})\n{result.stdout}"
    print(block)
    output.append(block)
    if result.returncode:
        raise SystemExit(result.returncode)
(base/"verify.log").write_text("\n".join(output), encoding="utf8")
