#!/usr/bin/env python3
"""Fill .lake/packages with APFS clones of an existing build of the same dependency revisions.

    python3 scripts/seed_packages.py <folder of built packages> ...

The first folder that holds every git dependency of lake-manifest.json at its pinned revision is
used. The clones (`cp -c`, macOS with APFS) take no extra disk space, and nothing is downloaded or
rebuilt. Dependencies that are already present at the pinned revisions are left as they are; at other
revisions they are replaced. The script fails if no folder matches, since a build of the dependencies
from source takes hours.
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEST = ROOT / ".lake" / "packages"
PINS = {e["name"].strip("«»"): e["rev"]
        for e in json.loads((ROOT / "lake-manifest.json").read_text())["packages"] if e["type"] == "git"}


def mismatches(folder: Path) -> list[str]:
    bad = []
    for name, rev in PINS.items():
        found = ""
        if (folder / name / ".git").exists():
            found = subprocess.run(["git", "-c", "safe.directory=*", "-C", str(folder / name), "rev-parse", "HEAD"],
                                   capture_output=True, text=True).stdout.strip()
        if found != rev:
            bad.append(f"{name} at {found[:9] or 'nothing'}, pinned at {rev[:9]}")
    return bad


def main() -> None:
    if not mismatches(DEST):
        print("The dependencies are already present at the pinned revisions.")
        return
    for seed in map(Path, sys.argv[1:]):
        bad = mismatches(seed)
        if bad:
            print("Seed not usable:\n  " + "\n  ".join(bad))
            continue
        # Clone next to the target and move into place only when every copy succeeded.
        partial = DEST.with_name("packages.partial")
        shutil.rmtree(partial, ignore_errors=True)
        partial.mkdir(parents=True)
        for name in PINS:
            subprocess.run(["cp", "-c", "-R", str(seed / name), str(partial / name)], check=True)
        if DEST.exists():
            shutil.rmtree(DEST)
        partial.rename(DEST)
        print(f"Cloned {len(PINS)} built dependencies.")
        return
    raise SystemExit("No build of the dependencies at the pinned revisions was found.")


if __name__ == "__main__":
    main()
