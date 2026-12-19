"""A14 through A17 replay. Python 3.10+, with assertions enabled."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FROZEN = HERE / "frozen"
REVIEW = Path("independent_review/a14_independent")
MANIFEST = "20c0786cb5a2783a135eb1061910edc8c84306eb579f2f74ec62bdb2d76b8fd5"


def check_manifest(path, directory, pin=None):
    data = path.read_bytes()
    if pin and sha256(data).hexdigest() != pin:
        raise RuntimeError(f"The manifest changed: {path.name}")
    seen = set()
    for line in data.decode("utf-8-sig").splitlines():
        h, name = line.split("  ", 1)
        target = (directory / name).resolve()
        if target in seen or not target.is_relative_to(directory):
            raise RuntimeError(f"Unexpected path {name}")
        if sha256(target.read_bytes()).hexdigest() != h:
            raise RuntimeError(f"Digest mismatch: {name}")
        seen.add(target)
    print(f"{path.name} verified {len(seen)} files", flush=True)


def run(cwd, *args, capture=False):
    print(">", " ".join(args), flush=True)
    cmd = [sys.executable, "-B", *args[1:]] if args[0] == "python" else list(args)
    result = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT)
    if capture:
        output = result.stdout.decode("utf-8", "replace")
        print(output, end="", flush=True)
    result.check_returncode()
    return output if capture else None


def lean(work):
    proj = work / "TwoPoint_A"
    proj.mkdir(exist_ok=True)
    for name in ("lean-toolchain", "lakefile.lean", "TwoPoint/Law.lean",
                 "TwoPoint/EndpointA14.lean", "TwoPoint/TransportA15.lean",
                 "TwoPoint/ErgodicA16.lean", "TwoPoint/ErgodicA17.lean"):
        target = proj / name
        target.parent.mkdir(exist_ok=True)
        shutil.copyfile(FROZEN / "TwoPoint_A" / name, target)
    if "version 4.19.0," not in run(proj, "lean", "--version", capture=True):
        raise RuntimeError("Expected Lean 4.19.0")
    run(proj, "lake", "build", "TwoPoint.Law")
    pattern = re.compile(r"'TP\.(\w+)\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    for module, name, count in (("EndpointA14", "A14_Lean.log", 8), ("TransportA15", "LeanA15.log", 4),
                                ("ErgodicA16", "LeanA16.log", 6), ("ErgodicA17", "LeanA17.log", 7)):
        fn = f"TwoPoint/{module}.lean"
        source = (proj / fn).read_text("utf-8-sig")
        names = re.findall(r"(?m)^theorem (\w+)", source)
        out = run(proj, "lake", "env", "lean", fn, capture=True)
        actual = pattern.findall(out)
        expected = pattern.findall((FROZEN / "TwoPoint_A" / name).read_text("utf-8-sig"))
        if (actual != expected or len(actual) != count or [n for _, n, _ in actual] != names
                or any(ns != module or not set(ax.split(", ") if ax else []) <= {"propext", "Classical.choice", "Quot.sound"}
                       for ns, _, ax in actual)
                or re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", source)
                or re.search(r"warning:|error:|sorryAx", out)):
            raise RuntimeError(f"Lean verification failed for {module}")
        print(f"{count} axiom lists matched {name}", flush=True)


def independent(work, rebuild):
    # The independent scripts write next to themselves. Leave the supplied
    # results intact and compare new results with them before removing the copy.
    dest = work / REVIEW
    src = FROZEN / REVIEW
    shutil.copytree(src, dest)
    archive = "TwoPoint_A/A14-review.zip"
    (work / "TwoPoint_A").mkdir(exist_ok=True)
    shutil.copyfile(FROZEN / archive, work / archive)
    files = ["plane_check.txt", "tail_values.txt", "mesh.json", "independent.txt",
             "rings.csv", "comparison.txt", "node_delta.csv"]
    if rebuild:
        files.extend(["abel_nodes.json", "same_nodes.json", "original_r.json", "original_x.json"])
    for name in files:
        (dest / name).unlink()
    run(dest, "python", "plane_check.py", "--save")
    run(dest, "python", "tail_recompute.py")
    run(dest, "python", "radial.py")
    if rebuild:
        run(dest, "python", "abel.py")
        run(dest, "python", "-c", "import same_row as s; s.store('same_nodes.json',s.part((1,1))[1])")
        run(dest, "python", "compare.py", "r")
        run(dest, "python", "compare.py", "x")
    run(dest, "python", "enclose.py")
    run(dest, "python", "compare.py")
    for name in files:
        if (dest / name).read_bytes().splitlines() != (src / name).read_bytes().splitlines():
            raise RuntimeError("Independent result differs: " + name)
    print(f"Matched {len(files)} independent result files, allowing for line endings.", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--quick", action="store_true", help="omit the original A14 full grid run")
    ap.add_argument("--lean", action="store_true", help="also build and check all 25 Lean statements")
    ap.add_argument("--rebuild-nodes", action="store_true",
                    help="also regenerate the four archived node arrays, including the independent run")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    print(sys.version, flush=True)
    check_manifest(HERE / "FROZEN.sha256", FROZEN, MANIFEST)
    run(HERE, "python", "verify_freeze.py")
    run(FROZEN, "python", "TwoPoint_A/auditA14.py", "--hashes")
    run(FROZEN, "python", "TwoPoint_A/experiments/radius15.py")
    run(FROZEN, "python", "TwoPoint_A/experiments/seam16.py")
    run(FROZEN, "python", "TwoPoint_A/experiments/spike17.py")
    run(FROZEN, "python", "independent_review/ergodic_a16_a17_checks.py")
    run(FROZEN, "python", "independent_review/a15_bounds_review.py")
    run(FROZEN, "python", "independent_review/a14_crosscheck.py")
    run(FROZEN, "python", "independent_review/a16_a17_independent/independent.py")
    run(FROZEN, "python", "independent_review/a16_a17_independent/base_independent.py")
    run(HERE, "python", "check_drift.py")
    with TemporaryDirectory(dir=HERE) as folder:
        if args.lean:
            lean(Path(folder))
        independent(Path(folder), args.rebuild_nodes)
    run(FROZEN, "python", "TwoPoint_A/auditA14.py", *(["--quick"] if args.quick else []))
    check_manifest(HERE / "FROZEN.sha256", FROZEN, MANIFEST)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
