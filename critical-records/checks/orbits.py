"""Finite checks of the orbit and energy arguments, with exact rational weights.

The logarithmic identities are checked before taking logarithms. Counts and
finite comparisons do not test constants in the asymptotic upper or lower bounds.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil, comb

from examples import H, itinerary
from integers import branch, future, nearest, pair, stats, winners, words


def margin(x, n):
    w, y = itinerary(x, n)
    s = sum(w)
    best, old = H(n, y), H(n-1, y)
    if Q(branch(w)[0], 2**s) == best > old:
        return (best-old) * 2**s / 3**n
    return Q(0)


def period():
    """Compare two different recursions on every row of the first eight periods."""
    rows = positive = loss = 0
    for n in range(1, 9):
        active = {}
        assert H(n, 1) == 1-Q(3, 4)**n
        for y in range(1, 2*3**n, 2):
            rows += 1
            old, best = H(n-1, y), H(n, y)
            top, w = winners(n, y % 3**n)[:2]
            assert old <= best == top < y
            if old == best:
                continue
            positive += 1
            x, end = pair(w)
            assert len(w) == n and x not in active
            assert x < 2**(sum(w)+1) and y == end
            assert itinerary(x, n) == (w, y)
            current = margin(x, n)
            assert 0 < current <= Q(1, 3)
            assert (y-old)/(y-best) == 1+current/x
            active[x] = sum(w), current
            later = margin(x, n+1)
            assert 0 <= later <= current
            loss += later == 0
            if n > 1:
                assert current <= margin(x, n-1)
            if y == 1:
                assert x == 1 and current == later == Q(1, 3)

        # Compare rows with a direct enumeration in a band of radius one.
        predicted, direct = defaultdict(Q), defaultdict(Q)
        for x, (s, g) in active.items():
            if 2**(s-1) <= 3**n <= 2**(s+1):
                predicted[s] += g/2**(s+1)
        mid = nearest(n)
        for s in range(max(n, mid-1), mid+2):
            if not 2**(s-1) <= 3**n <= 2**(s+1):
                continue
            for w in words(n, s):
                record, _, _, (x, _, h, prev, *_) = stats(n, w)
                if record:
                    g = (h-prev) * 2**s / 3**n
                    assert active[x] == (s, g)
                    direct[s] += g/2**(s+1)
        assert predicted == direct
        for l in range(1+n//2):
            stock = {x for x, (s, _) in active.items() if s in direct and x >= 2**(s-l)}
            shells = Counter()
            for j in range(l+1):
                shells.update(x for x, (s, _) in active.items() if s in direct
                              and 2**(s-j) <= x < 2**(s+1-j))
            assert shells == Counter(stock)
    assert loss > 0
    print("Full periods", rows, "rows,", positive, "positive rows,", loss, "immediate losses")


def prefix_counts():
    """Count fixed-depth future cylinders both by direct iteration and by CRT."""
    checks = hits = 0
    for n in range(1, 7):
        words_by_length = defaultdict(list)
        mid = nearest(n)
        for s in range(max(n, mid-1), mid+2):
            for w in words(n, s):
                if stats(n, w)[0]:
                    words_by_length[s].append(w)
        total = sum(map(len, words_by_length.values()))
        density = sum(Q(len(group), 2**(s+1)) for s, group in words_by_length.items())
        for m in (0, 1, 3):
            residues = defaultdict(list)
            for s, group in words_by_length.items():
                for w in group:
                    x, y = pair(w)
                    labels = [future(y + j*2*3**n, m) for j in range(2**m)]
                    assert sorted(labels) == list(range(2**m))
                    for j, label in enumerate(labels):
                        residues[label].append((x+j*2**(s+1), 2**(s+1+m)))
            for z, length in ((0, 1), (0, 2049), (2**65-3, 1235)):
                hist = Counter()
                for x in range(z+1-z%2, z+length, 2):
                    w, y = itinerary(x, n)
                    if sum(w) in words_by_length and margin(x, n):
                        hist[future(y, m)] += 1
                for label in range(2**m):
                    expected = sum((z+length-1-r)//q - (z-1-r)//q for r, q in residues[label])
                    assert hist[label] == expected
                    assert abs(expected - density*length/2**m) <= total
                    checks += 1
                    hits += expected
    print("Fixed-depth discrepancies", checks, "cylinders,", hits, "hits with repetition")


def partial_descent():
    """Test the worst completion and the fair mass by an independent count."""
    # A pair of rational parameters in the proof's open range.
    # log2(3)+1/16 < 17/10 < 1 + (3/2)/2 follows by integer powers.
    assert 3**80 < 2**131
    beta, sigma = Q(17, 10), Q(3, 2)
    gap = min(1-beta/2, 1-beta+sigma/2)
    assert gap > 0
    cases = completions = 0
    for j in range(1, 11):
        u = int(beta*j)
        for m in range(ceil(sigma*j), 2*j+1):
            size = min(u, m)
            count = 0
            for prefix in range(2**size):
                ones = prefix.bit_count()
                extension = any(ones + tail.bit_count() >= j for tail in range(2**(u-size)))
                assert extension == (ones + u-size >= j)
                if extension:
                    assert ones-Q(size, 2) >= gap*j
                    count += 1
                completions += 1
            assert count == sum(comb(size, k) for k in range(max(0, j+size-u), size+1))
            cases += 1
    print("Partial descent", cases, "budgets,", completions, "observed prefixes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    period()
    prefix_counts()
    partial_descent()
