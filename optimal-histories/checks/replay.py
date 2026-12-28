"""Compare the executable Lean table, grouping and tests with exact inverse data."""
from collections import Counter
from fractions import Fraction
from math import prod
import subprocess

from build import HERE, require
from examples import cutoff, exact_price, groups, layer, visible


def bit(b):
    return "true" if b else "false"


def registers(tables, n, y):
    """Independent maximum. Use inverse prices, shortcut parity branches and
    the closed formula for the total number of operations."""
    high = 0
    for i in range(1, n+1):
        p = exact_price(tables, i-1, y)
        den = 3**i << (3*(i-1))
        high = max(high, den, 8*p, 3*i)
        for s in range(i, 3*i):
            top = p << s
            u = top // den
            high = max(high, top, (3**i*u) << (3*i-s))
            for _ in range(s):
                if u % 2:
                    u = 3*u + 1
                high = max(high, u)
                u //= 2
    ops = (20*n**3 + 55*n**2 + 41*n)//2
    require(high.bit_length() <= 6*n+2+y.bit_length(), "Intermediate size")
    return ops, high


def expected():
    tables = [{1: (Fraction(0), ())}]
    active = {}
    extrema = {}
    for n in range(1, 6):
        tables.append(layer(tables[-1], n))
        rows = visible(tables, n)
        active[n] = {r.y: r for r in rows}
        extrema[n] = (min(r.x for r in rows if r.x > 1), max(r.ratio for r in rows if r.y > 1))
    for n in range(1, 5):
        lo, hi = extrema[n]
        future, peak = extrema[n+1]
        labels = active[n]
        flag = any(y != 1 and r.detected for y, r in labels.items())
        yield f"L {n} {lo} {hi.numerator} {hi.denominator} {bit(flag)} {bit(future>lo)} {bit(peak<hi)}"
        tags = groups(labels.values())
        for y, (h, _) in tables[n].items():
            x = labels[y].x if y in labels else 0
            a, b = tags.get(x, (0, 0))
            p, q = (exact_price(tables, k, y) for k in [n-1, n])
            ops, high = registers(tables, n, y)
            yield f"C {n} {y} {q} {ops} {high}"
            yield f"R {n} {y} {p} {q} {x} {a} {b} {bit(cutoff(n)*(y-h)<y)}"
        for a, b in set(tags.values()) | {(0, 0)}:
            group = [r for r in labels.values() if tags[r.x] == (a, b)]
            num = prod(8*exact_price(tables, n-1, r.y) for r in group)
            den = prod(exact_price(tables, n, r.y) for r in group)
            yield f"B {n} {a} {b} {num} {den}"


def replay():
    result = subprocess.run(["lake", "env", "lean", "--run", "Audit/Replay.lean"], cwd=HERE,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8", errors="replace").splitlines()
    require(result.returncode == 0, "\n".join(output[-30:]))
    data = Counter(expected())
    found = Counter(output)
    require(data == found, f"Missing {list(data-found)[:3]}. Extra {list(found-data)[:3]}.")
    counts = Counter(s[0] for s in output)
    print(f"{counts['L']} full layers, {counts['R']} rows and {counts['B']} pairs of block products.")
    print(f"{counts['C']} operation counts and register maxima agree.")
    print("Lean and the inverse calculation agree on the two columns, labels, tags,")
    print("certificates, empty and nonempty groups, extrema and next-layer tests.")


if __name__ == "__main__":
    replay()
