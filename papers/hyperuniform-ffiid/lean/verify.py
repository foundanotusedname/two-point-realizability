"""Check the release from a clean copy, auditing each theorem via Lean."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = sorted(ROOT.rglob("*.lean"))
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b")
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}

def main():
    if not shutil.which("lean") or not shutil.which("lake"):
        raise SystemExit("Add the Lean 4.19.0 bin directory to PATH first.")
    records = []
    with tempfile.TemporaryDirectory(dir=ROOT) as path:
        work = Path(path)
        (work / "TwoPoint").mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
        imports, names = [], []
        for source in SOURCES:
            rel = source.relative_to(ROOT)
            if ".lake" in rel.parts:
                continue
            body = source.read_text(encoding="utf-8")
            if BAD.search(body):
                raise SystemExit(f"Forbidden token in {rel}")
            shutil.copyfile(source, work / rel)
            if source.name == "lakefile.lean":
                continue
            imports.append("import " + ".".join(rel.with_suffix("").parts))
            namespace = []
            for line in body.splitlines():
                found = re.match(r"^namespace\s+([\w.]+)", line)
                if found:
                    namespace.append(found[1])
                if re.match(r"^end\s+[\w.]+", line) and namespace and line.split()[1] == namespace[-1]:
                    namespace.pop()
                thm = re.search(r"^\s*(?:@\[.*?\]\s+)?(?:protected\s+)?(?:theorem|lemma)\s+([\w.']+)", line)
                if thm:
                    names.append(".".join(namespace + [thm[1]]))
        def run(*args):
            proc = subprocess.run(args, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace")
            if proc.returncode:
                print(proc.stdout)
                raise SystemExit(proc.returncode)
            return proc.stdout.strip()
        version = run("lean", "--version")
        if "version 4.19.0," not in version:
            raise SystemExit(version)
        records.append(version)
        run("lean", "lakefile.lean")
        run("lake", "build")
        if not names or len(set(names)) != len(names):
            raise SystemExit("No declarations or duplicate theorem names")
        audit = imports + ["#print axioms " + name for name in names]
        (work / "Audit.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
        log = run("lake", "env", "lean", "Audit.lean")
        for name in names:
            match = re.search(re.escape("'" + name + "' ") +
                              r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
            if not match or set(re.findall(r"[\w.]+", match[1] or "")) - ALLOWED:
                raise SystemExit(f"Missing or unexpected dependencies for {name}\n{log}")
        records.extend((log, f"PASS {len(imports)} modules, {len(names)} theorems"))
    (ROOT / "logs").mkdir(exist_ok=True)
    (ROOT / "logs" / "axioms.txt").write_bytes(("\n".join(records) + "\n").encode("utf-8"))
    print(records[-1])

if __name__ == "__main__":
    main()
