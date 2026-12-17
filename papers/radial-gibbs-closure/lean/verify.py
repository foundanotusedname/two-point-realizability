"""Check all five Lean modules in a new build directory, using only Lean and Lake."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import uuid

ROOT = Path(__file__).resolve().parent
EXPECTED = {"Canonical", "GibbsEnergy", "GibbsTriple", "Law", "RadialRoots"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Bin directory of Lean 4.19.0 (default PATH)")
    opts = parser.parse_args()
    env = os.environ.copy()
    if opts.bin:
        env["PATH"] = str(opts.bin.resolve()) + os.pathsep + env["PATH"]
    env.pop("LEAN_PATH", None)
    lake = shutil.which("lake", path=env["PATH"])
    lean = shutil.which("lean", path=env["PATH"])
    if not lake or not lean:
        parser.error("Set PATH or pass --bin with the Lean 4.19.0 bin directory")

    names = []
    files = sorted((ROOT / "TwoPoint").glob("*.lean"))
    if {p.stem for p in files} != EXPECTED:
        raise RuntimeError("Unexpected Lean module inventory")
    for f in [ROOT / "lakefile.lean", *files]:
        src = f.read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|axioms|native_decide)\b", src):
            raise RuntimeError(f"Excluded token in {f.name}")
        if f in files:
            scope = re.search(r"^namespace (\S+)", src, re.M)[1]
            names += [scope + "." + name for name in
                      re.findall(r"^(?:lemma|theorem)\s+(\S+)", src, re.M)]

    build = ROOT / (".build-" + uuid.uuid4().hex)
    build.mkdir()
    try:
        for f in ("lean-toolchain", "lakefile.lean"):
            shutil.copyfile(ROOT / f, build / f)
        (build / "TwoPoint").mkdir()
        for f in files:
            shutil.copyfile(f, build / "TwoPoint" / f.name)

        def run(*args):
            result = subprocess.run(args, cwd=build, env=env, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout or result.returncode)
            return result.stdout.strip()

        version = run(lean, "--version")
        if "version 4.19.0," not in version:
            raise RuntimeError(version)
        print(version)
        run(lean, "lakefile.lean")
        print(run(lake, "build"))
        query = "\n".join(["import TwoPoint." + f.stem for f in files] +
                          ["#print axioms " + name for name in names])
        (build / "Audit.lean").write_text(query + "\n", encoding="utf-8")
        output = run(lake, "env", "lean", "Audit.lean")
        found = {}
        for name, deps in re.findall(
                r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                output):
            found[name] = set(deps.replace("\n", " ").replace(" ", "").split(",")) - {""}
        if set(found) != set(names) or any(s - ALLOWED for s in found.values()):
            raise RuntimeError(output)
        logs = ROOT / "logs"
        logs.mkdir(exist_ok=True)
        (logs / "axioms.txt").write_text(version + "\n" + output + "\n", encoding="utf-8",
                                         newline="\n")
        print(f"PASS {len(files)} modules, {len(names)} theorems. See logs/axioms.txt")
    finally:
        if build.resolve().parent == ROOT and build.name.startswith(".build-"):
            shutil.rmtree(build)


if __name__ == "__main__":
    main()
