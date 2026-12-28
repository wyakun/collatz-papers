"""Run the Lean premise, normalization and axiom checks. Use after lake build."""
import argparse
from collections import Counter
import re
import subprocess
import sys

from build import HERE, project, read, require, uncommented, BANNED
from verification_index import AUDIT, check_index, declarations, qualify

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Direct occurrences in types among the named declarations. In particular
# direct_equivalence compares I with the byte check. packed_suffices concludes I.
TABLE = """
Grid.build_data Grid.direct_equivalence Grid.packed_suffices Law.at_entropy Z_entropy all_births
all_moments all_moments_explicit arrivals_at barrier_exists count_both count_upper critical_moment
critical_sum_bound critical_tails crossing_kernel dimension_upper entropy_null
entropy_summable inv_sum joint_laws label_count largeLoss_dimension law_one left_law mass_convergence
partition power_variation renewal_exists series_threshold set_variation sharp_endpoint
slices small_gauge spike_null support_convergence tail_compare tail_lower tail_upper
terminal_laws theta_bound top_sum total_decrease tree_dimension
""".split()
DIOPHANTINE = ["old_estimate", "total_decrease"]


def verify_inputs(text, named):
    for code, expected in [("I", TABLE), ("S", DIOPHANTINE), ("L", DIOPHANTINE)]:
        require(text.count(f"Checked the expanded types for {code}.") == 1,
                f"Missing expanded-type check for {code}")
        found = set(re.findall(rf"^Explicit {code} (\S+)$", text, re.M)) & named
        required = {qualify(key) for key in expected}
        require(found == required,
                f"Inspect {code} in the types of {sorted(found ^ required)}")
        print(f"{code} occurs explicitly in {len(found)} named types. " +
              " ".join(sorted(k.removeprefix("Collatz.Weights.") for k in found)))


def paired(path):
    text = read(AUDIT / path)
    checks = re.findall(r"^#check (\S+)$", text, re.M)
    prints = re.findall(r"^#print axioms (\S+)$", text, re.M)
    require(checks and checks == prints, f"Unpaired commands in {path}")
    return checks


def commands(full):
    paper = paired("Main.lean")
    definitions = paired("Definitions.lean")
    named = {qualify(k) for k in declarations() if not k.startswith(("B2.", "Histories."))}
    require(len(named) == 1458, f"Check inventory of {len(named)} article declarations")
    ordered = list(dict.fromkeys(paper + definitions))
    if full:
        ordered += sorted(named - set(ordered))
    parts = [read(AUDIT / "Closure.lean")]
    contract = read(AUDIT / "Contracts.lean")
    require(not BANNED.search(uncommented(contract)), "Inspect the premise checks")
    count = len(re.findall("^example ", contract, re.M))
    require(count == 294, "Missing premise or normalization checks")
    require(contract.startswith("module\n\nimport Weights\n"), "Unexpected contract imports")
    parts.append(contract.removeprefix("module\n\nimport Weights\n"))
    parts.extend(f"#check {n}\n#print axioms {n}" for n in ordered)
    parts.extend(f"#print {n}" for n in definitions)
    return "\n".join(parts), ordered, named, count, paper, definitions


def audit(full, show, artifacts=False):
    modules = project()
    if artifacts:
        from artifacts import compare
        compare(modules)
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
    local = re.search(r"Of these, (\d+) declarations from (\d+) modules belong to Weights\.", text)
    require(visible and local and int(visible[2]) == len(modules)
            and int(local[2]) == sum(HERE in p.parents for p in modules.values())
            and int(local[1]) >= len(named), "Incomplete closure audit")
    verify_inputs(text, named)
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
    parser.add_argument("--artifacts", action="store_true", help="also require current Lake traces")
    args = parser.parse_args()
    audit(args.all, args.show, args.artifacts)
