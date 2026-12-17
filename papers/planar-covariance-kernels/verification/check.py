"""Replay the finite certificates shipped with the planar covariance preprint."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b")


def require(condition, error):
    if not condition:
        raise SystemExit(error)


def run(args):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    require(result.returncode == 0, f"{args[0]} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def check_module(executable, name, expected_count):
    source = (ROOT / name).read_text(encoding="utf-8")
    module = Path(name).stem
    declarations = {f"{module}.{name}" for name in re.findall(r"^theorem\s+(\w+)", source, re.M)}
    require(re.findall(r"^import\s+(\S+)", source, re.M) == ["Std"], f"Unexpected imports in {name}")
    require(not FORBIDDEN.search(source), f"Unexpected proof command in {name}")
    require(len(declarations) == expected_count, f"Unexpected theorem count in {name}")
    output = run([executable, name])
    require(not re.search(r": (?:warning|error):", output), output)
    reports = AXIOM_REPORT.findall(output)
    require(len(reports) == expected_count and {d for d, _ in reports} == declarations,
            f"Axiom reports do not match the declarations in {name}")
    for theorem, axioms in reports:
        require(set(axioms.split(", ") if axioms else []) <= STANDARD_AXIOMS,
                f"Unexpected axiom dependency for {theorem}")
    print(f"{module}: {expected_count} declarations and axiom reports verified", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="path to the Lean executable")
    parser.add_argument("--sources-only", action="store_true",
                        help="verify the archived source bytes without running Lean or the arithmetic checks")
    args = parser.parse_args()
    manifest = json.loads((ROOT / "manifest.json").read_bytes())
    for filename, expected in manifest["sha256"].items():
        require(sha256((ROOT / filename).read_bytes()).hexdigest() == expected,
                f"Source hash mismatch for {filename}")
    print(f"{len(manifest['sha256'])} source hashes verified", flush=True)
    if args.sources_only:
        return
    exe = str(Path(args.lean).resolve()) if args.lean != "lean" else "lean"
    require("version " + manifest["leanVersion"] + "," in run([exe, "--version"]),
            f"Use Lean {manifest['leanVersion']}.")
    for filename, count in manifest["declarations"].items():
        check_module(exe, filename, count)
    print(run([sys.executable, "-B", "B2_sharp_verify.py"]).rstrip(), flush=True)


if __name__ == "__main__":
    main()
