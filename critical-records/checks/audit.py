"""Check paper statements, definitions, outer premises and axiom dependencies.

Run after lake build. Use --all for the complete named source inventory and
--show to compare the Lean types and definitions to the mathematical claims.
A dependency check alone cannot verify that correspondence.
"""
import argparse
import re
import subprocess
import sys
from collections import Counter

from build import HERE, project
from verification_index import check_index, declarations, read, require

AUDIT = HERE / "Audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "Collatz.B2."


def paired(file):
    source = read(AUDIT / file)
    checks = re.findall(r"^#check (\S+)$", source, re.M)
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    require(checks and checks == names, f"Check the pairing of audit commands in {file}.")
    return names


def collect(full):
    main = paired("Main.lean")
    expected = main.copy()
    printed = []
    named = {PREFIX + name for name in declarations()}
    require(set(main) <= named, "A paper item is missing from the source inventory.")
    if full:
        printed = re.findall(r"^#print (Collatz\.\S+)$", read(AUDIT / "Definitions.lean"), re.M)
        require(printed == paired("Definitions.lean"), "Check the definition audit.")
        expected.extend(x for x in printed if x not in main)
        expected.extend(sorted(named - set(expected)))
    closure = read(AUDIT / "Closure.lean")
    commands = [f"#check {name}\n#print axioms {name}" for name in expected]
    source = "\n".join([closure, *commands, *(f"#print {name}" for name in printed)])
    rows = re.findall(
        r"^    \(\x60\x60(Collatz\.\S+), ([01]), \d+, \d+, \d+\)", closure, re.M)
    endpoints = dict(rows)
    require(len(rows) == len(endpoints) == 51 and endpoints.keys() <= set(main),
            "The premise audit must cover the listed analytic endpoints.")
    require(endpoints.get(PREFIX + "records") == "1" and
            endpoints.get(PREFIX + "Band.band_mass") == "0",
            "Check the input profiles of the joint theorem and the band bounds.")
    return expected, source, endpoints, main, named


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="also check every named source declaration and print the definitions")
    parser.add_argument("--show", action="store_true", help="include the full Lean output")
    args = parser.parse_args()
    modules = project()
    labels = check_index()
    expected, source, endpoints, paper, named = collect(args.all)
    sys.stdout.flush()
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HERE,
                            input=source.encode(), stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    text = result.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    if result.returncode or args.show:
        sys.stdout.buffer.write(result.stdout)
        sys.stdout.buffer.flush()
    if result.returncode:
        sys.exit(result.returncode)
    require(not re.search(r"^.*:\d+:\d+: warning:", text, re.M),
            "Unexpected Lean warning. Inspect with --show.")
    reports = re.findall(
        r"^'([^\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        text, re.M)
    actual = Counter(n for n, _ in reports)
    missing = Counter(expected) - actual
    extra = actual - Counter(expected)
    require(not missing and not extra,
            f"Unexpected axiom output. Missing {list(missing)[:8]}, extra {list(extra)[:8]}.")
    used = {a.strip() for _, axioms in reports for a in axioms.split(",") if a.strip()}
    require(used <= ALLOWED, f"Unexpected dependencies {sorted(used - ALLOWED)}")
    visible = re.search(r"Checked (\d+) visible declarations from (\d+) modules\.", text)
    local = re.search(r"Of these, (\d+) declarations from (\d+) modules belong to Records\.", text)
    require(visible and int(visible[2]) == len(modules) and local and
            int(local[2]) == sum(base == HERE for base in modules.values()) and
            int(local[1]) >= len(named), "Imported module count or declaration coverage mismatch.")
    guarded = re.search(r"Verified the outer premises of (\d+) analytic endpoints\.", text)
    require(guarded and int(guarded[1]) == len(endpoints), "Incomplete premise check.")
    print(visible[0], local[0])
    print(guarded[0], sum(x == "1" for x in endpoints.values()), "use the two external inputs.")
    print(f"{labels} paper items, {len(paper)} check pairs, {len(set(paper))} distinct names.")
    print(f"{len(reports)} axiom reports for {len(actual)} distinct names, "
          f"including {len(actual.keys() & named)} of {len(named)} named article declarations.")
    print("Axioms in these reports", ", ".join(sorted(used)) or "none")


if __name__ == "__main__":
    main()
