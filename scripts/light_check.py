#!/usr/bin/env python3
"""Light check of the Lean sources, without building them.

Fails if a tracked Lean file contains `sorry`, `admit`, `native_decide` or an `axiom` outside comments, if a
tracked module is not imported by the root (the build and the axiom audit would miss it), or if the lakefile
and the manifest pin a direct dependency at different revisions. The full check is the build and the axiom
audit.

    python3 scripts/light_check.py
"""
import json
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\b")


def strip_comments(text: str) -> str:
    """Remove nested block comments and line comments, keeping line breaks."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def main() -> None:
    names = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT).decode().split("\0")
    problems, imports = [], {}
    for name in filter(None, names):
        parts = PurePosixPath(name).with_suffix("").parts
        module = ".".join(parts[1:] if parts[0].startswith("section ") else parts)
        code = strip_comments((ROOT / name).read_text())
        imports[module] = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", code, re.M)
        problems += [f"{name}:{n}: {line.strip()}" for n, line in enumerate(code.splitlines(), 1)
                     if FORBIDDEN.search(line) or AXIOM.match(line)]
    reached, todo = set(), ["MotivicDuality"]
    while todo:
        module = todo.pop()
        if module in imports and module not in reached:
            reached.add(module)
            todo += imports[module]
    problems += [f"{m} is not imported by MotivicDuality" for m in sorted(set(imports) - reached)]

    pinned = {e["name"].strip("«»"): e.get("rev") for e in
              json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    for block in (ROOT / "lakefile.toml").read_text().split("[[require]]")[1:]:
        name, rev = (re.search(rf'^{key}\s*=\s*"([^"]+)"', block, re.M).group(1) for key in ("name", "rev"))
        if pinned.get(name) != rev:
            problems.append(f"{name}: lakefile and manifest pin different revisions")
    if problems:
        sys.exit("Light check failed:\n  " + "\n  ".join(problems))
    print(f"Light check passed: {len(reached)} modules, all imported by the root; no sorry, admit, native_decide or axiom.")


if __name__ == "__main__":
    main()
