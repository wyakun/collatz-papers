"""Evaluate the coefficient in Section 10 at D = 1 without floating point.

Use --lean after lake build to compare against the rational Lean program.
The comparison is a numerical regression test. The proof of evaluate_cast
does not use the results of #eval.
"""
import argparse
import re
import subprocess
from fractions import Fraction as Q

from build import HERE
from integers import stats, words


def band(n):
    # For n >= 1, the upper end n log_2(3) + 1 is below 2 n + 1.
    return [s for s in range(2*n+1) if 2**s <= 2*3**n <= 2**(s+2)]


def coefficient(n, durations):
    total = Q()
    for s in durations:
        for word in words(n, s):
            record, _, _, (_, _, height, old, *_) = stats(n, word)
            if record:
                # The factor 2^s in the normalized margin cancels.
                total += (height-old) / (2*3**n)
    return total


def evaluate(cases):
    source = ["import Records.Rational", "open Collatz.B2.Exact"]
    for n, durations in cases.items():
        values = ", ".join(map(str, durations))
        source.append(f"#eval do\n  let q := evaluate {n} {{{values}}}\n"
                      f'  IO.println s!"C({n})={{q.num}}/{{q.den}}"')
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HERE,
                            input="\n\n".join(source).encode(), stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8", errors="replace").replace("\r", "")
    rows = re.findall(r"^C\((\d+)\)=(-?\d+)/(\d+)$", output, re.M)
    if result.returncode or len(rows) != len(cases):
        raise SystemExit("Lean evaluation failed\n" + output)
    return {int(n): Q(int(num), int(den)) for n, num, den in rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true",
                        help="compare the results with Exact.evaluate from Records.Rational")
    args = parser.parse_args()
    cases = {n: band(n) for n in range(1, 6)}
    expected = dict(enumerate([Q(1, 8), Q(5, 96), Q(3, 64), Q(49, 2304), Q(95, 4608)], 1))
    computed = {n: coefficient(n, ds) for n, ds in cases.items()}
    if computed != expected:
        raise SystemExit(f"Unexpected values from the gap words {computed}")
    for n, ds in cases.items():
        print(f"n = {n}, durations {ds}, C_n(1) = {computed[n]}")
    if args.lean:
        checked = evaluate(cases)
        if checked != computed:
            raise SystemExit(f"Unexpected results from the Lean program {checked}")
        print("All five coefficients agree with Exact.evaluate.")


if __name__ == "__main__":
    main()
