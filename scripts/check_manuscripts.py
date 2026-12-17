"""Check the paper-to-Lean links in the shared research repository."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formalization"
IMPORT = re.compile(r"^import\s+(Pilot(?:\.\w+)+)\s*$", re.MULTILINE)


def check(condition, error):
    if not condition:
        raise SystemExit(error)


def load(path):
    return json.loads(path.read_bytes())


def module_path(module):
    return FORMAL / (module.replace(".", "/") + ".lean")


def check_manuscript(folder):
    index = load(folder / "proof-index.json")
    tex = (folder / index["manuscript"]).read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    check(len(labels) == len(set(labels)), f"{folder.name} has duplicate LaTeX labels")
    refs = set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", tex))
    check(not refs - set(labels), f"{folder.name} has missing references {sorted(refs - set(labels))}")
    claim_labels = {key.split("/", 1)[1] for key in index["claims"]}
    published_labels = {key for key in labels if key.startswith(("th:", "thm:", "prop:"))}
    check(claim_labels == published_labels, f"{folder.name} has unindexed theorem labels or stale labels")

    entry = module_path(index["leanModule"])
    entry_text = entry.read_text(encoding="utf-8")
    seen = set(IMPORT.findall(entry_text))
    names = []
    modules = set()
    for claim in index["claims"].values():
        for proof in claim["proofs"]:
            names.append(proof["name"])
            path = FORMAL / proof["file"]
            check(path.is_file(), f"Missing proof source {path}")
            modules.add(path.relative_to(FORMAL).with_suffix("").as_posix().replace("/", "."))
            source = path.read_text(encoding="utf-8")
            name = re.escape(proof["name"].rsplit(".", 1)[-1])
            check(re.search(rf"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+(?:\w+\.)*{name}\b",
                            source, re.MULTILINE), f"Missing declaration {proof['name']} in {path}")
    printed = re.findall(r"^#print axioms\s+(\S+)", entry_text, re.MULTILINE)
    check(seen == modules, f"Wrong imports for {entry}")
    check(sorted(printed) == sorted(names), f"Wrong printed declarations for {entry}")
    check((folder / "paper/main.pdf").is_file(), f"Missing PDF for {folder.name}")
    print(f"{folder.name}: {len(claim_labels)} statements, {len(printed)} Lean declarations")
    return index["leanModule"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="check the imported v2.0.0 source hashes")
    args = parser.parse_args()
    indexes = sorted((ROOT / "papers").glob("*/proof-index.json"))
    entries = {check_manuscript(path.parent) for path in indexes}
    aggregate = (FORMAL / "Pilot.lean").read_text(encoding="utf-8")
    check(entries and entries == set(IMPORT.findall(aggregate)), "Paper entry points and Pilot.lean differ")
    if args.audit:
        manifest = load(FORMAL / "audit/v2.0.0.json")
        for file, expected in manifest["modules"].items():
            digest = sha256((FORMAL / file).read_bytes()).hexdigest()
            check(digest == expected, f"Source hash differs for {file}")
        print(f'{len(manifest["modules"])} audited source hashes verified')


if __name__ == "__main__":
    main()
