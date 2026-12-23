"""Check the paper's Lean audit entries in one compiler invocation, after lake build.

This also executes the project-wide check in Audit/Closure.lean. A successful
axiom check cannot determine whether a formal statement matches the paper.
Use --show and the links in verification.md to compare their hypotheses.
"""
import argparse
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

from verification_index import check_index

ARTICLE = Path(__file__).resolve().parents[1]
LEAN = ARTICLE / "lean"
AUDIT = LEAN / "Audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    return path.read_text(encoding="utf-8")


def collect(full):
    paths = [AUDIT / "Main.lean", AUDIT / "Statements.lean"]
    closure = AUDIT / "Closure.lean"
    if full:
        paths.extend(sorted(set(AUDIT.glob("*.lean")) - {*paths, closure}))
    expected = []
    label_count = check_index()
    for path in paths:
        src = read(path)
        checks = re.findall(r"^#check (\S+)$", src, re.M)
        names = re.findall(r"^#print axioms (\S+)$", src, re.M)
        if not checks or checks != names:
            sys.exit(f"Unpaired commands in {path.name}")
        expected.extend(names)
    program = read(closure) + "\n" + "\n".join(
        f"#check {name}\n#print axioms {name}" for name in expected)
    return expected, program, label_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="also repeat the subject-specific audits")
    parser.add_argument("--show", action="store_true",
                        help="print every type and its axiom report")
    args = parser.parse_args()
    names, source, label_count = collect(args.all)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=LEAN,
                            input=source.encode(), stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    text = result.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    if result.returncode or args.show:
        sys.stdout.buffer.write(result.stdout)
        sys.stdout.buffer.flush()
    if result.returncode:
        sys.exit(result.returncode)
    reports = re.findall(
        r"^'([^\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        text, re.M)
    if Counter(n for n, _ in reports) != Counter(names):
        sys.exit("Incomplete or unexpected #print axioms output. Inspect with --show.")
    used = {a.strip() for _, axioms in reports for a in axioms.split(",") if a.strip()}
    if used - ALLOWED:
        sys.exit(f"Unexpected dependencies: {sorted(used - ALLOWED)}")
    visible = re.search(r"Checked (\d+) visible declarations from (\d+) modules\.", text)
    modules = 1 + sum(1 for _ in (LEAN / "Collatz").rglob("*.lean"))
    if not visible or int(visible[2]) != modules:
        sys.exit("The imported article module count does not match the source tree.")
    print(visible[0])
    print(f"{label_count} paper labels, {len(reports)} reports, "
          f"{len(set(names))} distinct checked names.")
    print("Axioms in these reports:", ", ".join(sorted(used)) or "none")


if __name__ == "__main__":
    main()
