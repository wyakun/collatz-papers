"""Run the Lean premise, normalization and axiom checks. Use after lake build."""
import argparse
from collections import Counter
import re
import subprocess
import sys

from build import HERE, project, read, require, uncommented, BANNED
from verification_index import AUDIT, check_index, declarations, qualify

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def paired(path):
    text = read(AUDIT / path)
    checks = re.findall(r"^#check (\S+)$", text, re.M)
    prints = re.findall(r"^#print axioms (\S+)$", text, re.M)
    require(checks and checks == prints, f"Unpaired commands in {path}")
    return checks


def commands(full):
    paper = paired("Main.lean")
    definitions = paired("Definitions.lean")
    named = {qualify(k) for k in declarations() if not k.startswith("B2.")}
    require(len(named) == 981, f"Check inventory of {len(named)} article declarations")
    ordered = list(dict.fromkeys(paper + definitions))
    if full:
        ordered += sorted(named - set(ordered))
    parts = [read(AUDIT / "Closure.lean")]
    contract = read(AUDIT / "Contracts.lean")
    require(not BANNED.search(uncommented(contract)), "Inspect the premise checks")
    count = len(re.findall("^example ", contract, re.M))
    require(count == 161, "Missing premise or normalization checks")
    require(contract.startswith("module\n\nimport Histories\n"), "Unexpected contract imports")
    parts.append(contract.removeprefix("module\n\nimport Histories\n"))
    parts.extend(f"#check {n}\n#print axioms {n}" for n in ordered)
    parts.extend(f"#print {n}" for n in definitions)
    return "\n".join(parts), ordered, named, count, paper, definitions


def audit(full, show):
    modules = project()
    items = check_index()
    source, names, named, count, paper, defs = commands(full)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HERE,
                          input=source.encode("utf-8"), stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    text = proc.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    if show or proc.returncode:
        sys.stdout.buffer.write(proc.stdout)
        sys.stdout.buffer.flush()
    if proc.returncode:
        raise SystemExit(proc.returncode)
    require(not re.search(r":\d+:\d+: warning:", text), "Unexpected Lean warning, use --show")
    reports = re.findall(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)", text, re.M)
    actual = Counter(n for n, _ in reports)
    missing, extra = Counter(names) - actual, actual - Counter(names)
    require(not missing and not extra,
            f"Axiom output mismatch. Missing {list(missing)[:6]}, extra {list(extra)[:6]}")
    used = {a.strip() for _, axs in reports for a in axs.split(",") if a.strip()}
    require(used <= ALLOWED, f"Unexpected axioms {sorted(used - ALLOWED)}")
    visible = re.search(r"Checked (\d+) visible declarations from (\d+) project modules\.", text)
    local = re.search(r"Of these, (\d+) declarations from (\d+) modules belong to Histories\.", text)
    require(visible and local and int(visible[2]) == len(modules)
            and int(local[2]) == sum(HERE in p.parents for p in modules.values())
            and int(local[1]) >= len(named), "Incomplete closure audit")
    print(visible[0], local[0])
    print(f"{items} paper items, {len(set(paper))} distinct result references, "
          f"{count} type and definition checks, {len(defs)} printed definitions.")
    print(f"{len(reports)} individual axiom reports. "
          f"{len(actual.keys() & named)} of {len(named)} named article declarations.")
    print("Axioms used", ", ".join(sorted(used)) or "none")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="print axioms of every named declaration")
    parser.add_argument("--show", action="store_true", help="include the full Lean output")
    args = parser.parse_args()
    audit(args.all, args.show)
