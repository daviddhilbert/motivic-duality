#!/usr/bin/env python3
"""Axiom audit for the formalization.

Fails if any declaration of the libraries MotivicDuality and MotivicDualitySectionN depends on an axiom other than propext, Classical.choice and
Quot.sound (so `sorry` and `native_decide` are caught too). Run it after `lake build`, from any folder:

    python3 scripts/axiom_audit.py
"""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = r'''import Lean
import MotivicDuality
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    if (env.header.moduleNames[i]!).toString.startsWith "MotivicDuality" then
      modules := modules + 1
      for c in env.header.moduleData[i]!.constNames do
        checked := checked + 1
        for a in (← collectAxioms c) do
          unless allowed.contains a do
            bad := bad.push s!"{c} uses {a}"
  if modules == 0 then
    throwError "axiom audit: no modules found"
  unless bad.isEmpty do
    throwError "axiom audit failed:\n{"\n".intercalate bad.toList}"
  logInfo m!"axiom audit: {checked} declarations in {modules} modules use only propext, Classical.choice, Quot.sound"
'''


def main() -> None:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(LEAN)
        path = Path(f.name)
    try:
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                capture_output=True, text=True)
    finally:
        path.unlink(missing_ok=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    if result.returncode:
        raise SystemExit("axiom audit failed")


if __name__ == "__main__":
    main()
