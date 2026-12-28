"""An independent forward stress test of the signed comparison in Section 7.

Build each table from forward starts alone. The signed tests do not call the
inverse recursion or the row solver. Optional --compare also checks each
completed forward layer against a separate backward calculation. Store 2^(3n) times the optimal
INTERCEPT, indexed by y//2 modulo 3^n. Then test all starts in the box,
including those whose paths are omitted from the display.
"""
import argparse
from collections import Counter
from fractions import Fraction


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def advance(x, n):
    s = 0
    for _ in range(n):
        x = 3*x+1
        a = (x & -x).bit_length()-1
        x >>= a
        s += a
    return x, s


def paths(n):
    for x in range(1, 1 << (3*n), 2):
        y, s = advance(x, n)
        yield x, y, s


def price(tables, n, y):
    layer = tables[n]
    return (y << (3*n)) - layer[(y//2) % len(layer)]


def forward_table(tables, n):
    # Every new maximum has a representative x < 2^(s+1) <= 2^(3n).
    # A class with no new maximum keeps the previous intercept.
    period = 3**n
    entries = [v << 3 for v in tables[-1]] * 3
    for x, y, s in paths(n):
        if s < 3*n and x < (1 << (s+1)):
            check(y < 2*period, "wrong endpoint", x, y, n)
            offset = (y << (3*n)) - (period*x << (3*n-s))
            if offset > entries[y//2]:
                entries[y//2] = offset
    tables.append(entries)


def read(tables, k, y):
    # Use only on a strict increase. Check all decoded starts by replay.
    q, r = divmod(price(tables, k, y), 3**k)
    check(q > 0 and r == 0, "bad price", k, y, q, r)
    d = (q & -q).bit_length()-1
    z, t = q >> d, 3*k-d
    check(k <= t < 3*k and advance(z, k) == (y, t), "decode", k, y, z, t)
    return z, t


def observed(tables, n):
    least, largest = 1 << (3*n), Fraction(1)
    for y in range(3, 2*3**n, 2):
        old = 8*price(tables, n-1, y)
        new = price(tables, n, y)
        if new < old:
            x, _ = read(tables, n, y)
            least = min(least, x)
            largest = max(largest, Fraction(old, new))
    check(1 < least < (1 << (n+1)) and largest > 1, "empty", n)
    return least, largest


def shortest(tables, n, x, y, s, count):
    # Find the least length that can tie or win. At its first crossing
    # the optimum is strict in that layer. Its label gives one witness.
    for k in range(1, n):
        if price(tables, k, y) << s <= 3**n*x << (3*k):
            z, t = read(tables, k, y)
            e = s-t
            check(e == 0 or e >= 2, "clocks", n, x, k, z, e)
            v, rem = divmod(3**(n-k)*x, 1 << e)
            check(z == v and 3*rem < (1 << e), "strip", n, x, k, z)
            count["witness"] += 1
            count["exact witness"] += rem == 0
            return
    raise ArithmeticError("no shorter witness", n, x)


def stress(tables, n):
    lo, hi = observed(tables, n)
    records, best = None, Fraction(1)
    period = 3**n
    count = Counter()
    for x, y, s in paths(n):
        count["starts"] += 1
        left = price(tables, n-1, y) << s
        right = period*x << (3*(n-1))
        # The quotient left/right is exactly exp(d_n(x)).
        if advance(x, 1)[0] == 1:
            check(3*x*left == (3*x+1)*right, "direct", x, n)
            count["excluded"] += 1
            continue
        if left <= right:
            count["tie"] += left == right
            shortest(tables, n, x, y, s, count)
            continue
        count["positive"] += 1
        count["translated"] += y > 2*period
        check(y != 1, "positive at fixed point", n, x)
        z, t = read(tables, n, y)
        delta = (x << t) - (z << s)
        check(0 <= 3*delta < 1 << s, "same-length bound", n, x, z)
        if x != z:
            check(2*z < x and delta > 0, "dominance", n, x, z)
            count["same-length loss"] += 1
        records = x if records is None else min(records, x)
        best = max(best, Fraction(left, right))
    check((records, best) == (lo, hi), "signed extrema", n, records, best, lo, hi)
    check(count["starts"] == count["positive"]+count["witness"]+count["excluded"], "partition")
    return count, lo, hi


def boundaries():
    # A witness with equal energy. It is not of minimum length.
    check(advance(23, 3) == advance(69, 2) == (5, 7) and 3*23 == 69, "tie")
    # The proposed clocks fit the narrow strip but the endpoints disagree.
    check(advance(31, 4) == (161, 4) and advance(209, 1) == (157, 2)
          and 4*209+1 == 3**3*31, "different endpoints")


def main(depth, compare):
    boundaries()
    if compare:
        from examples import layer, exact_price
        inverse = [{1: (Fraction(0), ())}]
        comparisons = 0
    tables = [[0]]
    total = Counter()
    keys = ["starts", "excluded", "positive", "translated", "same-length loss",
            "witness", "tie", "exact witness"]
    print("n", *keys, "least", "factor", sep=" | ")
    for n in range(1, depth+1):
        forward_table(tables, n)
        count, lo, hi = stress(tables, n)
        if compare:
            inverse.append(layer(inverse[-1], n))
            for y in range(1, 2*3**n, 2):
                check(price(tables, n, y) == exact_price(inverse, n, y), "columns", n, y)
                comparisons += 1
        total.update(count)
        print(n, *(count[key] for key in keys), lo, hi, sep=" | ", flush=True)
    if compare:
        print(f"All {comparisons} prices agree with the inverse calculation.")
    print("All", *(total[key] for key in keys), sep=" | ")
    print("Forward prices, signed extrema, same-length dominance and shortest witnesses agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=5)
    parser.add_argument("--compare", action="store_true",
                        help="also compare the forward tables with the inverse calculation")
    args = parser.parse_args()
    check(args.depth >= 1, "positive depth required")
    main(args.depth, args.compare)
