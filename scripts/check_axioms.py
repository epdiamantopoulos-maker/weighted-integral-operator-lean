#!/usr/bin/env python3
"""Print the axioms used by every theorem of the library and check that they are only
Lean's standard axioms (propext, Classical.choice, Quot.sound); in particular no theorem
depends on `sorryAx`. Run from the root of the project, after `lake build`:

    python3 scripts/check_axioms.py
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

names = []
for f in sorted((ROOT / "Semigroup").glob("*.lean")):
    text = f.read_text(encoding="utf-8")
    ns = re.search(r"^namespace\s+(\S+)", text, re.M)
    for m in re.finditer(r"^theorem\s+(\S+)", text, re.M):
        names.append((ns.group(1) + "." if ns else "") + m.group(1))

check = ROOT / ".lake" / "AxiomsCheck.lean"
check.parent.mkdir(exist_ok=True)
check.write_text("import Semigroup\n" + "".join(f"#print axioms {n}\n" for n in names),
                 encoding="utf-8")
out = subprocess.run(["lake", "env", "lean", str(check)], cwd=ROOT,
                     capture_output=True, text=True).stdout
used = re.findall(r"^'(.+)' depends on axioms: \[([^\]]*)\]", out, re.M)
plain = re.findall(r"^'(.+)' does not depend on any axioms", out, re.M)
bad = [(n, a) for n, a in used if set(x.strip() for x in a.split(",")) - STANDARD]
print(f"{len(names)} theorems; {len(used) + len(plain)} reported by #print axioms")
for n, a in bad:
    print(f"NONSTANDARD  {n}: {a}")
if bad or len(used) + len(plain) != len(names):
    print(out[-2000:])
    sys.exit(1)
print("all theorems use only propext, Classical.choice and Quot.sound (or no axioms)")
