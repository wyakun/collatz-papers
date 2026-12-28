"""Check the source tree and the five dependency locks, then build Weights."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "lean"
BASE = {
    "Weights": HERE,
    "Histories": ROOT.parent / "optimal-histories" / "lean",
    "Records": ROOT.parent / "critical-records" / "lean",
    "Collatz": ROOT.parent / "fourier-rees" / "lean",
}
BALLOT = ROOT.parent / "shifted-powers" / "lean"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED = {"Histories": 39, "Records": 159, "Collatz": 454, "Weights": 130}
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|extern|"
    r"implemented_by|trustCompiler|ofReduceBool|ofReduceNat)\b")
IMPORT = re.compile(r"^(?:(?:public|meta) )*import (?:all )?([\w.]+)\s*$", re.M)


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def locked():
    reference = None
    for base in [*BASE.values(), BALLOT]:
        require(read(base / "lean-toolchain").strip() == TOOLCHAIN, f"Wrong toolchain in {base}")
        packages = json.loads(read(base / "lake-manifest.json"))["packages"]
        require(all(p["type"] == "git" for p in packages), f"Local path in lock at {base}")
        current = {p["name"]: (p["url"], p["rev"]) for p in packages}
        require(len(packages) == len(current) == 9 and current["mathlib"][1] == MATHLIB,
                f"Unexpected dependencies in {base}")
        if reference is not None:
            require(current == reference, f"Dependency locks disagree at {base}")
        reference = current
    return reference


def uncommented(source):
    # Auxiliary source scan only. Audit/Closure.lean checks the actual environment.
    while "/-" in source:
        new = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", source, flags=re.S)
        require(source != new, "Unbalanced Lean block comment")
        source = new
    return re.sub(r"--.*", "", source)


def project(verbose=True):
    locks = locked()
    found = {}

    def visit(name):
        if name in found:
            return
        base = BASE[name.split(".")[0]]
        path = base / Path(*name.split(".")).with_suffix(".lean")
        if not path.is_file() and name.startswith("Collatz."):
            path = BALLOT / Path(*name.split(".")).with_suffix(".lean")
        require(path.is_file(), f"Missing module {name} at {path}")
        found[name] = path
        plain = uncommented(read(path))
        if match := BANNED.search(plain):
            raise SystemExit(f"Unexpected token {match[0]} in {path}")
        for dep in IMPORT.findall(plain):
            root = dep.split(".")[0]
            if root in BASE:
                visit(dep)
            else:
                require(root in {"Mathlib", "Lean", "Std", "Init", "Batteries"},
                        f"Inspect import {dep} in {path}")

    visit("Weights")
    files = set((HERE / "Weights").rglob("*.lean")) | {HERE / "Weights.lean"}
    diff = files ^ {p for p in found.values() if HERE in p.parents}
    require(not diff, f"Missing or extra article imports {diff}")
    counts = Counter(name.split(".")[0] for name in found)
    require(counts == EXPECTED, f"Unexpected project module counts {counts}")
    require(sum(BALLOT in p.parents for p in found.values()) == 13,
            "Inspect the division of sources between the first two companions")
    if verbose:
        print(f"{len(locks)} matching dependency revisions in five locks. "
              f"{len(found)} modules ({counts['Weights']} Weights, {counts['Histories']} Histories, "
              f"{counts['Records']} Records, {counts['Collatz']} Collatz).", flush=True)
    return found


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check files and locks without building")
    args = parser.parse_args()
    project()
    if not args.check:
        subprocess.run(["lake", "build"], cwd=HERE, check=True)
