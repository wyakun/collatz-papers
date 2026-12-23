"""Independent finite checks for the paper, using only integer and rational arithmetic.

These are regression tests. In particular no finite orbit, cover, or truncation
is used here to infer a limiting exponent or a distributional limit.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def require(ok, *detail):
    if not ok:
        raise AssertionError(detail)


def valuation(m):
    if m <= 0:
        raise ValueError(m)
    return (m & -m).bit_length() - 1


def orbit(y, t):
    """Return the word, final comparison and path comparison by actual iteration."""
    x = y
    path = []
    safe = True
    for _ in range(t):
        b = x % 2
        path.append(b)
        x = (3 * x + 1) // 2 if b else x // 2
        safe = safe and x > y
    return tuple(path), x > y, safe


def above(j, s):
    return 3**s > 2**j


def bottom(t):
    return next(s for s in range(t + 1) if above(t, s))


def sample():
    """Count by a recursion on free words, checking each square shell separately."""
    t = 14

    def count(prefix, survival):
        @lru_cache(None)
        def go(j, s):
            if j and (survival or j == t) and not above(j, s):
                return 0
            if j == t:
                return 1
            if j < len(prefix):
                return go(j + 1, s + prefix[j])
            return go(j + 1, s + 1) + go(j + 1, s)

        return go(0, 0)

    for d, high, safe, other in [(2, 2572, 1152, 2368), (3, 6269, 3928, 734),
                                  (4, 4120, 3072, 3600)]:
        r = 1 if d % 2 else 2 + valuation(d)
        cut = (t + d - 1) // d
        for survival, expected in [(False, high), (True, safe)]:
            parts = []
            for k in range(cut):
                prefix = ((1,) * (d * k) + (0,) * r)[:t]
                multiplicity = 2 ** (len(prefix) - k - 1)
                parts.append(count(prefix, survival) * multiplicity)
            parts.append(2 ** (t - cut))
            require(sum(parts) == expected, d, survival, parts)
            if d == 2:
                target = ([0, 0, 0, 256, 384, 256, 128, 128] if survival else
                          [268, 368, 464, 512, 448, 256, 128, 128])
                require(parts == target, parts)
                print("Squares, t=14,", "survival" if survival else "endpoint", parts)
        require(count((1,) * r, True) * 2 ** (r - 1) == other, d, other)


def recovery(tmax=16):
    """Test the injection of Corollary 3.18, including its exact word weights."""
    tested = 0
    for d in range(3, 8):
        r = 1 if d % 2 else 2 + valuation(d)
        for t in range(d + 1, tmax + 1):
            b = bottom(t)
            if t < b + r:
                continue
            images = set()
            for k in range((b + d - 1) // d):
                n = t - d * k - r
                for suffix in product((0, 1), repeat=n):
                    if d * k + sum(suffix) != b:
                        continue
                    word = (1,) * (d * k) + (0,) * r + suffix
                    if not all(above(j, sum(word[:j])) for j in range(1, t + 1)):
                        continue
                    require(k > 0, d, t, k)
                    pair = k - 1, suffix + (1,) * d
                    require(pair not in images, d, t, k, pair)
                    images.add(pair)
                    image = (1,) * (d * pair[0]) + (0,) * r + pair[1]
                    require(len(image) == t and sum(image) == b, image)
                    require(3 ** sum(image[:-d]) < 2 ** (t - d), d, t, image)
                    source = Q(1, 2 ** (k + 1 + n))
                    target = Q(1, 2 ** (pair[0] + 1 + len(pair[1])))
                    require(target / source == Q(2, 2**d), d, t, k)
                    tested += 1
    require(tested > 0, "no recovery pairs")
    print(f"Recovery injection and exact mass ratio on {tested:,} retained pairs.")


def peaks(nmax=14):
    """Check the finite maximum factorization and the weights in Proposition 6.3.

    Each word has integer weight 3^s 2^(n-s), with common denominator 5^n.
    Heights are represented by the pair (time, count) and compared exactly.
    """
    positive, no_rise, first_blocks = [], [], []
    for n in range(nmax + 1):
        maxima = Counter()
        strict = Counter()
        # Count first blocks in the renewal identity of Theorem 6.7.
        first_blocks.append(0)
        for word in product((0, 1), repeat=n):
            j = s = best_time = best_count = 0
            min_time = min_count = 0
            stays_positive = True
            for j, bit in enumerate(word, 1):
                s += bit
                stays_positive = stays_positive and above(j, s)
                # The minimum excludes the initial vertex, including for n = 1.
                if j == 1 or 3 ** (s - min_count) < 2 ** (j - min_time):
                    min_time, min_count = j, s
                if 3 ** (s - best_count) > 2 ** (j - best_time):
                    best_time, best_count = j, s
            weight = 3**s * 2 ** (n - s)
            maxima[best_time, best_count] += weight
            if stays_positive:
                strict[s] += 1
                if n and min_time == n:
                    first_blocks[n] += 1
        no_rise.append(maxima[0, 0])
        positive.append(strict)
        expected = Counter()
        for i in range(n + 1):
            for s, count in positive[i].items():
                expected[i, s] += count * 3**s * 2 ** (i - s) * no_rise[n - i]
        require(expected == maxima and sum(maxima.values()) == 5**n, n)
        if n:
            # Multiply the fair-word identity by 2^n to obtain integer counts.
            total = sum(first_blocks[k] * sum(positive[n - k].values())
                        for k in range(1, n + 1))
            require(total == sum(strict.values()), "renewal", n, total, strict)
            b = bottom(n)
            z = Q(2, 3)
            lhs = sum(z ** (s - b) * count * 3**s * 2 ** (n - s)
                      for s, count in strict.items())
            rhs = sum(strict.values()) * 2**n * z ** (-b)
            require(lhs == rhs and strict[b] > 0, n, lhs, rhs)
        else:
            require(maxima == Counter({(0, 0): 1}), maxima)
    print(f"Finite maximum and jump weights through n={nmax}, including time zero.")
    print(f"First-block renewal identity through n={nmax} on {2**(nmax+1)-1:,} fair words.")


def cubic(m):
    return m * m * (2 * m - 3)


def cubic_law(t):
    """Reconstruct words from two quadratic centers and subballs modulo four."""
    words = Counter()
    cut = (t + 1) // 2
    for a in (0, 1):
        center = cubic(a) % (1 << t)
        words[orbit(center, t)[0]] += 2 ** (t - cut)
        for k in range(1, cut):
            n = min(2 * k + 3, t)
            for u in (1, 3):
                y = cubic(a + (u << k))
                require((y - center) % (1 << (2 * k)) == 0, a, k, u, t)
                prefix = orbit(y, n)[0]
                for suffix in product((0, 1), repeat=t - n):
                    words[prefix + suffix] += 2 ** (n - k - 2)
    return words


def cubics(tmax=14):
    total = 0
    for t in range(1, tmax + 1):
        predicted = cubic_law(t)
        actual = Counter()
        high = safe = 0
        for m in range(1 << t, 2 << t):
            word, h, a = orbit(cubic(m), t)
            actual[word] += 1
            high += h
            safe += a
        require(predicted == actual, "cubic histogram", t)
        h = sum(w for word, w in predicted.items() if above(t, sum(word)))
        a = sum(w for word, w in predicted.items()
                if all(above(j, sum(word[:j])) for j in range(1, t + 1)))
        require((h, a) == (high, safe), "cubic events", t)
        total += sum(actual.values())
    print(f"Cubic charts and actual orbits on {total:,} inputs. "
          f"At t={tmax}, endpoint={high}, survival={safe}.")


def first_block():
    """The zero convention in Section 8 uses weak survival and a strict endpoint."""
    def events(shift):
        raw = [m*m - shift for m in (2, 3)]
        starts = [max(x, 0) for x in raw]
        ends = [(3*x + 1)//2 if x % 2 else x//2 for x in starts]
        survived = sum(y >= x for x, y in zip(starts, ends))
        high = sum(y > x for x, y in zip(starts, ends))
        return survived, high, sum(x % 2 for x in raw), sum(x % 2 for x in starts)

    require(events(4) == (2, 1, 1, 1), "X^2 - 4 at t=1")
    require(events(5) == (1, 0, 1, 0), "X^2 - 5 at t=1")
    print("The first block distinguishes weak survival, strict endpoints and raw parities.")


def cube_gap():
    """Certify the decimal enclosure in the introduction using rational intervals."""
    def log_interval(y):
        x = Q(y - 1, y + 1)
        lower = 2 * sum(x ** (2 * i + 1) / (2 * i + 1) for i in range(20))
        return lower, lower + 2 * x**41 / (41 * (1 - x**2))

    l2, u2 = log_interval(2)
    l3, u3 = log_interval(3)
    al, au = Q("0.630929753"), Q("0.630929755")
    bl, bu = Q("0.629960524"), Q("0.629960526")
    require(al < l2 / u3 < u2 / l3 < au and (2 * bl)**3 < 2 < (2 * bu)**3,
            "slope or cubic bias")

    # Bound the linear center, squared spread and crossover time in Section 1.
    ll, lu = (al - bu) / (1 - bl), (au - bl) / (1 - bu)
    vl, vu = (1 - au) * bl / (1 - bl)**2, (1 - al) * bu / (1 - bu)**2
    require(Q("0.00261925") < ll < lu < Q("0.00261935"), "cubic center")
    require(Q("1.30305")**2 < vl < vu < Q("1.30315")**2, "cubic spread")
    require(246500 < vl / lu**2 < vu / ll**2 < 247500, "cubic scales")

    def part(lo, hi, left, right):
        a = (al - bu) / hi
        b = (au - bl) / lo
        require(0 < a < b < 1, "Taylor radius")
        error = b**4 / (1 - b)
        return (lo * (a**2 / 2 + left(a, b) / 6 - error),
                hi * (b**2 / 2 + right(a, b) / 6 + error))

    p, q = part(bl, bu, lambda a, b: -b**3, lambda a, b: -a**3)
    r, s = part(1 - bu, 1 - bl, lambda a, b: a**3, lambda a, b: b**3)
    require(Q("0.000002015") < p + r < q + s < Q("0.000002016"), "cubic gap")
    print("Rational bounds certify 0.000002015 < I_2 - I_3 < 0.000002016.")


if __name__ == "__main__":
    sample()
    recovery()
    peaks()
    cubics()
    first_block()
    cube_gap()
