"""Exact rational tests for Sections 6.2 and 6.3, optionally against Lean.

Run with --lean after lake build to compare the individual Boolean answers.
Execution is a finite cross-check. No proof uses the comparison.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import re
import subprocess

if not __debug__:
    raise SystemExit("Assertions must be enabled")

ROOT = Path(__file__).resolve().parents[1]
CAPS = (0, 1, 2, 3, 5)
LENGTHS = range(1, 8)


def rationals(cap):
    return {Fraction(a, b) for a in range(-cap, cap + 1) for b in range(1, cap + 1)}


def apply(word, t):
    for odd in word:
        t = (3*t + 1)/2 if odd else t/2
    return t


def backward(word, t):
    for odd in reversed(word):
        t = (2*t - 1)/3 if odd else 2*t
    return t


def answer(length, cap):
    allowed = rationals(cap)
    prefix = {}
    result = []
    for index in range(2**length):
        word = tuple((index >> i) & 1 for i in range(length))
        # Work forwards and backwards on every rational, without
        # imposing parity conditions on the rational inputs.
        hits = {r for r in allowed if apply(word, r) in allowed}
        preimages = {backward(word, r) for r in allowed}
        assert hits == allowed & preimages
        if cap**4 < 2**length:
            for r in hits:
                key = word[:length//2]
                assert prefix.setdefault(r, key) == key
        result.append(int(bool(hits)))
    return result


def lean_table():
    lines = [
        "import Crossings.Finite.RunSpeed",
        "open Crossings Crossings.Finite",
        "def rowWord (l i : ℕ) : Bits l := fun j => if i.testBit j.val then 1 else 0",
        "def row (l m : ℕ) := (List.range (2^l)).map fun i =>",
        "  if checkWord (rowWord l i) m then 1 else 0",
    ]
    lines += [f"#eval IO.println (String.ofList ((row {length} {cap}).map fun q => "
              "if q = 1 then '1' else '0'))" for length in LENGTHS for cap in CAPS]
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "lean",
                          input=("\n".join(lines) + "\n").encode(),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout.decode("utf-8-sig", errors="replace")
    if proc.returncode or not re.fullmatch(r"(?:[01]+\s+)+", out):
        raise SystemExit(out)
    return [[int(x) for x in line] for line in out.split()]


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--lean", action="store_true")
    args = options.parse_args()
    table = {(l, m): answer(l, m) for l in LENGTHS for m in CAPS}
    assert table[3, 1][6] == 0 and table[3, 2][6] == 1  # 011
    assert table[3, 1][7] == 1  # 111
    for l in LENGTHS:
        for a, b in zip(CAPS, CAPS[1:]):
            assert all(i <= j for i, j in zip(table[l, a], table[l, b]))
    count = sum(map(len, table.values()))
    print("Word and cap pairs", count, "solvable", sum(map(sum, table.values())))
    if args.lean:
        rows = lean_table()
        assert len(rows) == len(table)
        for (key, expected), actual in zip(table.items(), rows):
            assert expected == actual, (key, expected, actual)
        print("Lean checkWord agrees on all", count, "cases")


if __name__ == "__main__":
    main()
