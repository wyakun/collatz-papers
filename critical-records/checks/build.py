"""Validate the local article sources and locks before running Lake.

The directory names of the two earlier articles are part of the Lake
configuration. No local source or build path is written to the manifest.
"""
import argparse
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "lean"
B = ROOT.parent / "fourier-rees" / "lean"
D = ROOT.parent / "shifted-powers" / "lean"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ARTICLE_IMPORT = re.compile(r"^(?:public )?import ((?:Records|Collatz)(?:\.[\w.]+)?)\s*$", re.M)
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|"
    r"axiom|unsafe|implemented_by|extern|trustCompiler|ofReduceBool|ofReduceNat)\b")


def read(path):
    return path.read_text(encoding="utf-8")


def locked():
    data = []
    for base in HERE, B, D:
        tc = read(base / "lean-toolchain").strip()
        packages = json.loads(read(base / "lake-manifest.json"))["packages"]
        revisions = {p["name"]: p["rev"] for p in packages}
        if tc != "leanprover/lean4:v4.36.0" or revisions.get("mathlib") != MATHLIB:
            raise SystemExit(f"Unexpected toolchain or Mathlib revision in {base}")
        if len(revisions) != len(packages) or len(revisions) != 9:
            raise SystemExit(f"Check the dependency lock of {base}")
        data.append(revisions)
    if not data[0] == data[1] == data[2]:
        raise SystemExit("The dependency locks disagree.")
    return data[0]


def without_comments(source):
    # Only used to flag source tokens for inspection. The separate Lean
    # closure audit checks the declarations in the elaborated environment.
    while "/-" in source:
        simplified = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", source, flags=re.S)
        if simplified == source:
            raise SystemExit("Unbalanced comment in Lean source")
        source = simplified
    return re.sub(r"--.*", "", source)


def project():
    versions = locked()
    modules, shared = {}, set()

    def visit(name):
        if name in modules:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        owners = [base for base in (HERE, B, D) if (base / rel).is_file()]
        if not owners:
            raise SystemExit(f"Missing article source {rel}")
        owner = owners[0]
        source = read(owner / rel)
        if len(owners) > 1:
            if any(source != read(base / rel) for base in owners[1:]):
                raise SystemExit(f"Conflicting copies of {rel}")
            shared.add(name)
        modules[name] = owner
        bare = without_comments(source)
        if match := BANNED.search(bare):
            raise SystemExit(f"Inspect {name} for {match[0]}")
        for dep in ARTICLE_IMPORT.findall(bare):
            visit(dep)

    visit("Records")
    local = {p.relative_to(HERE).with_suffix("").as_posix().replace("/", ".")
             for p in (HERE / "Records").rglob("*.lean")}
    local.add("Records")
    diff = local ^ {n for n, base in modules.items() if base == HERE}
    if diff:
        raise SystemExit(f"Check the aggregate import list: {sorted(diff)}")
    counts = Counter(modules.values())
    print(f"{len(versions)} matching dependency revisions. {len(modules)} modules "
          f"({counts[HERE]} Records, {counts[B]} fourier-rees, {counts[D]} shifted-powers).")
    print(f"{len(shared)} shared sources agree across the earlier articles.")
    return modules


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="only check sources and locks")
    args = parser.parse_args()
    project()
    if not args.check:
        subprocess.run(["lake", "build"], cwd=HERE, check=True)
