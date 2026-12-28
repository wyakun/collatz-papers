"""Exact finite checks, independent of Lean and its forward single-row solver.

At each horizon compute the entire inverse table by predecessor recursion.
Reconstruct a winning path BACKWARDS from its actual endpoint. Check small
levels again by *unpruned* inverse enumeration, and compare the reconstructed
labels against a forward search. All decisions use integers or Fractions.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt, prod


def ensure(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def odd(x):
    ensure(x > 0, x)
    return x // (x & -x)


def path(start, steps):
    values, gaps = [start], []
    for _ in range(steps):
        w = 3 * values[-1] + 1
        gaps.append((w & -w).bit_length() - 1)
        values.append(odd(w))
    return tuple(values), tuple(gaps)


def ascend(y, word):
    for a in reversed(word):
        u = (y << a) - 1
        ensure(u > 0 and u % 3 == 0, y, a)
        y = u // 3
    return y


def endpoint(y, n):
    return y % (2*3**n)


def layer(previous, n):
    """Work with exact dyadic intercepts. In a tie keep a shorter path."""
    current = {}
    for y in range(1, 2*3**n, 2):
        best, word = previous[endpoint(y, n-1)]
        for a in range(1, n+3):
            u = (y << a) - 1
            if u % 3:
                continue
            h, prefix = previous[endpoint(u//3, n-1)]
            candidate = (3*h+1) / (1 << a)
            if candidate > best:
                best, word = candidate, prefix + (a,)
        current[y] = (best, word)
    return current


def lookup(tables, n, y):
    return tables[n][endpoint(y, n)][0]


def exact_price(tables, n, y):
    p = (y - lookup(tables, n, y)) * (1 << (3*n))
    ensure(p.denominator == 1 and p > 0, "scaled row", n, y)
    return int(p)


def paths_to(y, n, extra=3):
    """No dynamic programming. Also try extra exponents beyond the cutoff."""
    yield y, 0, 0
    if n:
        for a in range(1, n+3+extra):
            t = (y << a)-1
            if t % 3 == 0:
                for x, k, s in paths_to(t//3, n-1, extra):
                    yield x, k+1, s+a


def inverse_check(tables, n, y):
    paths = [(F(x*3**k, 1 << s), x, k) for x, k, s in paths_to(y, n)]
    best = min(p[0] for p in paths)
    winners = [(x, k) for v, x, k in paths if v == best]
    h, word = tables[n][y]
    ensure(best == y-h, "inverse value", n, y)
    if h > lookup(tables, n-1, y):
        ensure(winners == [(ascend(y, word), n)], "inverse uniqueness", n, y)
    return len(paths)


def forward_check(tables, n, actual):
    """Exhaust all starts that can fit the record duration and period bounds."""
    found = {}
    for x in range(1, 1 << (3*n), 2):
        values, gaps = path(x, n)
        y, s = values[-1], sum(gaps)
        if y >= 2*3**n:
            continue
        residual = F(x*3**n, 1 << s)
        if residual == y-lookup(tables, n, y) < y-lookup(tables, n-1, y):
            ensure(y not in found, "two winners", n, y)
            found[y] = x
    ensure(found == actual, "forward vs inverse", n)


def integer_solver(y, depth):
    """Independent replay with odd steps instead of counting shortcut parities."""
    p = y
    out = [p]
    for n in range(1, depth+1):
        bids = [8*p]
        for s in range(n, 3*n):
            z = (p << s) // ((3**n) << (3*(n-1)))
            if not z % 2:
                continue
            values, gaps = path(z, n)
            if values[-1] == y and sum(gaps) == s:
                bids.append(3**n*z << (3*n-s))
        p = min(bids)
        out.append(p)
    return out


@dataclass(frozen=True)
class Active:
    y: int
    x: int
    vertices: tuple
    gaps: tuple
    ratio: F
    jump: F
    detected: bool


def groups(rows):
    """Union via a vertex dictionary. Repetitions are internal to one path."""
    parent = {r.x: r.x for r in rows}

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    owner = {}
    for r in rows:
        for u in r.vertices:
            a, b = root(r.x), root(owner.setdefault(u, r.x))
            parent[max(a, b)] = min(a, b)
    lengths = defaultdict(list)
    for r in rows:
        seen = {}
        for i, u in enumerate(r.vertices):
            if u in seen:
                lengths[root(r.x)].append(i-seen[u])
            seen[u] = i
    return {r.x: (root(r.x), min(lengths[root(r.x)], default=0)) for r in rows}


def cutoff(n):
    return prod((F(6*j+4, 6*j+3) for j in range(n)), start=F(1))


def visible(tables, n):
    active = []
    q = cutoff(n)
    for y, (h, word) in tables[n].items():
        old = lookup(tables, n-1, y)
        ensure(0 <= old <= h < y, n, y)
        ensure(h == 0 if y % 3 == 0 else h >= F(1, 4), "unit floor", n, y)
        if old == h:
            continue
        x = ascend(y, word)
        values, gaps = path(x, n)
        s = sum(word)
        ensure(values[-1] == y and gaps == word and len(word) == n, "realization", n, y)
        ensure(x < (1 << (s+1)) and (1 << s) <= 4*7**(n-1), "duration", n, y)
        p = exact_price(tables, n, y)
        ensure(p % 3**n == 0 and odd(p//3**n) == x, "odd decoding", n, y)
        ensure(p == (3**n*x << (3*n-s)), "decoded clock", n, y)
        ratio = (y-old)/(y-h)
        ensure(1 < ratio <= 1+F(1, 3*x), "margin", n, y)
        detected = q*(y-h) < y
        if detected:
            ensure(len(set(values[:-1])) < n, "distinct inputs", n, y)
        active.append(Active(y, x, values, gaps, ratio, h-old, detected))
    return active


def moments(rows, n):
    """Enclose the three-halves moment by rationals, using integer square roots."""
    scale = 1 << 96
    lower = F(0)
    total = F(0)
    for row in rows:
        d = row.jump
        sq = isqrt(d.numerator*scale**2 // d.denominator)
        lower += d * F(sq, scale)
        total += d
    j = total / 3**n
    lo = lower / 3**n
    hi = lo + j/scale
    # J <= 0.874 D with D = moment^(2/3).
    ensure(j**3 <= F(874, 1000)**3 * lo**2, "mean", n)
    return j, lo, hi


def generation(rows, n, earlier, previous_moment):
    """Check paired jumps, lift indices, the birth sandwich and contraction."""
    by_x = {r.x: r for r in rows}
    ensure(len(by_x) == len(rows) and by_x[1].ratio == F(4, 3), "labels", n)
    j, lo, hi = moments(rows, n)
    if n == 1:
        return by_x, lo
    ensure(hi**2 <= F(96455, 100000)**3 * previous_moment**2, "contraction", n)
    children = defaultdict(dict)
    born = []
    for r in rows:
        t = r.vertices[-2]
        lift, v = divmod(t, 2*3**(n-1))
        a = r.gaps[-1]
        ensure(a not in children[v], "repeated exponent", n, v, a)
        children[v][a] = (r.jump * (1 << a), lift)
        ensure((lift > 0) == (r.x not in earlier), "new label", n, r.x)
        if lift:
            born.append(r)
        else:
            ensure(earlier[r.x].ratio >= r.ratio, "old score", n, r.x)
    parents = {r.y: r.jump for r in earlier.values()}
    for v, d in children.items():
        m = max(d)
        ensure(m % 2 == 0 and set(d) == set(range(1, m+1)), "exponents", n, v)
        w = [d[a][0] for a in range(1, m+1)]
        ensure(w[::2] == w[1::2] and w == sorted(w, reverse=True), "pairs", n, v)
        ensure(w[0] <= 3*parents[v], "jump bound", n, v)
        lifts = [i for _, i in d.values()]
        ensure(len(set(lifts)) == m, "repeated lift", n, v)
        positive = sorted(i for i in lifts if i)
        inv = F(0)
        for k, t in enumerate(positive, 1):
            ensure(k == 1 or t >= 1 + (1 << (k-2)), "spacing", n, v, k)
            inv += F(1, t)
            ensure(inv <= F(227, 100)*(1-F(1, 1 << k)), "reciprocal", n, v, k)
    # Bounds from 1-1/r <= log r <= r-1. Avoid forming a huge denominator.
    unit = 1 << 96
    lower = sum((r.ratio.numerator-r.ratio.denominator)*unit//r.ratio.numerator for r in born)
    upper = sum(-((r.ratio.denominator-r.ratio.numerator)*unit//r.ratio.denominator) for r in born)
    ensure(j/6 <= F(lower, unit) <= F(upper, unit) <= F(227, 200)*j, "births", n)
    return by_x, lo


def constants():
    c, b, m = F(96455, 100000), F(227, 200), F(874, 1000)
    ensure(27 - (27+b*m)*c > F(1, 4000), "gap")
    ensure(F(2, 3) < m**3, "Holder")
    u, v = F(1732051, 10**6), F(1414213, 10**6)
    ensure(u**2 > 3 and v**2 < 2 and u/(2*v-1) < F(947295, 10**6), "radicals")
    ensure(F(947295, 10**6)**2 < c**3, "exponent")
    ensure(1+F(1, 2)+F(1, 3)+F(1, 5)+F(1, 9)+F(1, 8) < F(227, 100), "spacing")
    rate = F(3**8, 2**5)
    decay = rate / 256
    ensure(70*rate + 5 + F(3**16, 16) <= 70*rate**2, "shell")
    ensure(70*rate/(3*(1-decay)) <= 25000 and 256*decay**25 < 1, "tail")


def same_length():
    y, x, z = 692327, 1366009, 170751
    results = integer_solver(y, 12)
    vx, ax = path(x, 12)
    vz, az = path(z, 12)
    ensure(vx[-1] == vz[-1] == y, "equal-depth endpoint")
    px, pz = (F(3**12*v, 1 << sum(w)) for v, w in ((x, ax), (z, az)))
    ensure(F(results[12], 1 << 36) == pz < px < F(results[11], 1 << 33),
           "equal-depth loss")
    ensure(y-px == F(4287383, 1048576) and y-pz == F(602353, 131072), "earlier paper")
    ensure(y-F(results[11], 1 << 33) == F(1027559, 262144), "earlier shorter optimum")


def fixed_cycle(tables, n, rows):
    """The first admissible stopping time is later than the first product equality."""
    cutoff = prod(1+F(1, 3*(2*j+1)) for j in range(n))
    price = exact_price(tables, n, 1)
    prior = exact_price(tables, n-1, 1)
    passed = cutoff * price < 1 << (3*n)
    ensure(passed == (n >= 2), "fixed cycle trigger", n)
    ensure(F(8*prior, price) == F(4, 3), "cycle factor", n)
    active = [r for r in rows if r.y == 1]
    ensure([r.x for r in active] == [1] and active[0].vertices == (1,)*(n+1),
           "cycle label", n)
    if passed:
        ensure(price == 6 * prior, "cycle recurrence", n)


def check(depth, forward, inv):
    constants()
    same_length()
    tables = [{1: (F(0), ())}]
    summary = {}
    earlier, lower = {}, F(0)
    raw_count = 0
    departed = set()
    for n in range(1, depth+1):
        tables.append(layer(tables[-1], n))
        rows = visible(tables, n)
        tags = groups(rows)
        fixed_cycle(tables, n, rows)
        current, lower = generation(rows, n, earlier, lower)
        ensure(not departed.intersection(current), "reappearing label", n)
        departed.update(earlier.keys()-current.keys())
        if n <= inv:
            raw_count += sum(inverse_check(tables, n, y) for y in tables[n])
        if n <= forward:
            forward_check(tables, n, {r.y: r.x for r in rows})
        # Two columns for all endpoints, including translated endpoints.
        for y in tables[n]:
            prices = integer_solver(y, n)
            ensure(prices == [exact_price(tables, k, y) for k in range(n+1)], "solver", n, y)
        ensure(tags[1] == (1, 1), "fixed group", n)
        ensure({x for x in tags if tags[x][0] == 1} == {1}, "fixed isolation", n)
        least = min(x for x in current if x != 1)
        peak = max(r.ratio for r in rows if r.y != 1)
        ensure(1 < peak <= 1+F(1, 3*least), "factor", n)
        if earlier:
            old, previous_peak = summary[n-1]
            ensure(old <= least and peak <= previous_peak, "monotonicity", n)
            values, gaps = path(old, n)
            y, s = values[-1], sum(gaps)
            veto = (exact_price(tables, n-1, y) << s) <= (3**n*old << (3*(n-1)))
            ensure((old < least) == veto, "one row", n)
        summary[n] = least, peak
        if n == 4:
            ensure(tags[7] == tags[9] == (7, 0), "observed tag")
            block = {x for x in tags if tags[x] == (7, 0)}
            ensure(block == {7, 9} and prod(current[x].ratio for x in block) == F(256, 243),
                   "fourth-layer block")
            ensure(current[7].vertices == (7, 11, 17, 13, 5), "path 7")
            ensure(current[9].vertices == (9, 7, 11, 17, 13), "path 9")
            ensure(current[7].ratio == F(64, 63) and current[9].ratio == F(28, 27), "factors")
        print(f"{n:2} {3**n:7} {len(rows):6} {len(set(tags.values())):6} {least:6} {str(peak):>12}",
              flush=True)
        earlier = current
    ensure([summary[n] for n in range(3, 6)] ==
           [(7, F(22, 21)), (7, F(28, 27)), (9, F(28, 27))], "changes")
    for y, data in [(1, {3: 216, 4: 1296}), (5, {3: 2304, 4: 18144, 5: 139968}),
                    (13, {2: 792, 3: 6048, 4: 46656})]:
        for k, p in data.items():
            ensure(exact_price(tables, k, y) == p, "opening", k, y)
    print(f"Checked {raw_count} inverse histories through depth {inv} with three extra exponents.")
    print(f"Checked all odd starts below 2^(3n) for every 1 <= n <= {forward}.")
    print(f"Fixed cycle product is 4/3 at depths 1 through {depth}. The stopping test first passes at 2.")
    print("At depth 4 the pair (7, 0) has starts 7 and 9 and factor 256/243.")
    print("Prices, blocks, birth bounds, moments, extrema, vetoes and constants agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=8)
    parser.add_argument("--forward", type=int, default=5)
    parser.add_argument("--inverse", type=int, default=4)
    options = parser.parse_args()
    ensure(options.depth >= 5 and 0 <= options.forward <= options.depth
           and 0 <= options.inverse <= options.depth, "invalid horizons")
    print(" n    rows active groups  least       factor")
    check(options.depth, options.forward, options.inverse)
