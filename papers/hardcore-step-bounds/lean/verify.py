"""Rebuild the archived Lean modules and audit all named theorem dependencies."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Law", "EuclidA", "OrderA", "BandA", "LineA")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="directory containing Lean and Lake 4.19.0")
    options = parser.parse_args()
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    if options.bin:
        env["PATH"] = str(options.bin.resolve()) + os.pathsep + env["PATH"]

    declarations = []
    with tempfile.TemporaryDirectory(prefix="step-", dir=HERE) as temp:
        root = Path(temp)
        for config in ("lakefile.toml", "lean-toolchain"):
            shutil.copyfile(HERE / config, root / config)
        (root / "TwoPoint").mkdir()
        files = sorted((HERE / "TwoPoint").glob("*.lean"))
        if {source.stem for source in files} != set(MODULES):
            raise SystemExit("Unexpected Lean source list")
        for source in files:
            code = source.read_text(encoding="utf8")
            bad = re.search(r"\b(sorry|admit|axioms?|native_decide|unsafe)\b", code)
            if bad:
                raise SystemExit(f"Forbidden token in {source.name}: {bad[0]}")
            shutil.copyfile(source, root / "TwoPoint" / source.name)
            namespace = re.search(r"^namespace (\S+)", code, re.M)[1]
            declarations += [namespace+"."+name for name in re.findall(
                r"^(?:theorem|lemma)\s+(\S+)", code, re.M)]

        def run(program, *args):
            exe = shutil.which(program, path=env["PATH"])
            if not exe:
                raise SystemExit(f"Missing {program}. Set PATH or pass --bin.")
            result = subprocess.run([exe, *args], cwd=root, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    encoding="utf8", errors="replace")
            if result.returncode:
                print(result.stdout)
                raise SystemExit(result.returncode)
            return result.stdout.strip()

        version = run("lean", "--version")
        if not re.search(r"\bversion 4\.19\.0\b", version):
            raise SystemExit(f"Wrong Lean version: {version}")
        print(version)
        print(run("lake", "--version"))
        build = run("lake", "build")
        print(build)
        audit = ["import TwoPoint." + name for name in MODULES]
        audit += ["#print axioms " + name for name in declarations]
        (root/"Audit.lean").write_text("\n".join(audit)+"\n", encoding="utf8")
        raw = run("lake", "env", "lean", "Audit.lean")
        rows = re.findall(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            raw)
        if [name for name, _ in rows] != declarations or not declarations:
            raise SystemExit("Missing or unexpected dependency reports:\n" + raw)
        used = {v.strip() for _, deps in rows if deps for v in deps.split(",")}
        if used - ALLOWED:
            raise SystemExit(f"Unexpected axioms: {used-ALLOWED}")
    (HERE/"logs").mkdir(exist_ok=True)
    (HERE/"logs"/"axioms.txt").write_text(version+"\n"+raw+"\n", encoding="utf8")
    print(f"OK: {len(MODULES)} modules, {len(rows)} theorems, dependencies {sorted(used)}")


if __name__ == "__main__":
    main()
