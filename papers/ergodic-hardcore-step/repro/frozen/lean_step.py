"""Check one Lean file or build its Lake module from the nearest project."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="Lean source file")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--profile", action="store_true", help="show Lean timing breakdown")
    mode.add_argument("--build", action="store_true", help="refresh the module's .olean")
    args = parser.parse_args()

    source = args.file.resolve()
    if source.suffix != ".lean" or not source.is_file():
        parser.error(f"expected an existing .lean file: {source}")
    project = next(
        (parent for parent in source.parents
         if (parent / "lakefile.lean").is_file() or (parent / "lakefile.toml").is_file()),
        None,
    )
    if project is None:
        parser.error(f"no Lake project contains {source}")

    env = os.environ.copy()
    toolchain = project / "lean-toolchain"
    if os.name == "nt" and toolchain.is_file():
        version = toolchain.read_text(encoding="utf-8").strip().removeprefix("leanprover/lean4:v")
        if version == "4.19.0":
            portable = Path(__file__).resolve().parent / ".tools" / "lean-4.19.0-windows" / "bin"
            if (portable / "lake.exe").is_file():
                env["PATH"] = str(portable) + os.pathsep + env.get("PATH", "")

    manifest = project / "lake-manifest.json"
    if os.name == "nt" and manifest.is_file():
        config = json.loads(manifest.read_text(encoding="utf-8-sig"))
        packages = (project / (config.get("packagesDir") or ".lake/packages")).resolve()
        index = int(env.get("GIT_CONFIG_COUNT", "0"))
        for entry in config["packages"]:
            package = (packages / entry["name"]).resolve()
            if package.parent != packages or not (package / ".git").exists():
                continue
            env[f"GIT_CONFIG_KEY_{index}"] = "safe.directory"
            env[f"GIT_CONFIG_VALUE_{index}"] = package.as_posix()
            index += 1
        env["GIT_CONFIG_COUNT"] = str(index)

    lake = shutil.which("lake", path=env.get("PATH"))
    if lake is None:
        parser.error("Lake was not found in PATH or in the project's portable toolchain")

    relative = source.relative_to(project)
    if args.build:
        module = ".".join(relative.with_suffix("").parts)
        command = [lake, "build", f"+{module}:olean"]
    else:
        options = ["-Dprofiler=true"] if args.profile else []
        command = [lake, "env", "lean", *options, relative.as_posix()]
    print(f"{project} > lake {' '.join(command[1:])}", flush=True)
    started = time.perf_counter()
    result = subprocess.run(command, cwd=project, env=env, check=False)
    print(f"{source.name}: {time.perf_counter() - started:.2f}s, exit {result.returncode}")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
