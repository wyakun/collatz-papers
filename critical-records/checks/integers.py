"""Independent comparisons of finite tables, classes and translated counts.

The last gap search stops only when both maxima have a rigorous upper
bound. At depth at most n a nonempty path ending in gap a has gain and
intercept at most 3^n / 2^(n-1+a), by the one-step affine recursion. The
empty path has gain one. A residue always denotes a positive odd lift.
All decisions, including the choice of duration, use integer arithmetic
or exact fractions.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil

from examples import H, itinerary


def nearest(n):
    """Nearest integer to n log2(3), via the square of 3^n."""
    return (9**n).bit_length() // 2


def branch(word):
    c = s = 0
    for a in word:
        c = 3*c + (1 << s)
        s += a
    return c, s


def pair(word):
    c, s = branch(word)
    x = ((2**s - c) * pow(3**len(word), -1, 2**(s+1))) % 2**(s+1)
    return x, (3**len(word)*x + c) >> s


def words(n, s):
    for cuts in combinations(range(1, s), n-1):
        yield tuple(b-a for a, b in zip((0,) + cuts, cuts + (s,)))


@lru_cache(None)
def winners(n, y):
    """Largest intercept and its word, best (gain, normalized shift) and its word."""
    best, word, key, other = F(0), (), (F(1), F(0)), ()
    if n == 0 or y % 3 == 0:
        return best, word, key, other
    a = 2 if y % 3 == 1 else 1
    while True:
        cap = F(3**n, 2**(n-1+a))
        if cap <= best and cap < key[0]:
            break
        z = ((y*2**a - 1)//3) % (3**(n-1))
        p, v, (gain, shift), u = winners(n-1, z)
        value = (1+3*p) / 2**a
        if value > best or (value == best and len(v)+1 < len(word)):
            best, word = value, v + (a,)
        # Append the last step. Its normalized intercept is one third.
        lex = 3*gain / 2**a, shift + 1/(3*gain)
        if lex > key:
            key, other = lex, u + (a,)
        a += 2
    return best, word, key, other


def stats(n, word):
    c, s = branch(word)
    value = F(c, 2**s)
    x, y = pair(word)
    best, rival, key, other = winners(n, y % 3**n)
    old = winners(n-1, y % 3**(n-1))[0]
    data = x, y, value, old, best, rival, key, other
    return value == best > old, other == word, old < value < best, data


def future(y, m):
    code = 0
    for j in range(m):
        y = (3*y+1)//2 if y % 2 else y//2
        code |= (y % 2) << j
    return code


def rival_examples():
    a = (1, 1, 1, 1, 2, 2, 3)
    b = (1, 1, 1, 1, 1, 1, 2, 3, 1, 3)
    c = (2, 1, 2, 1, 2, 1, 4, 2, 1, 1, 2, 1)
    assert stats(7, a)[:2] == (True, False)
    assert stats(10, b)[:2] == (False, True)
    assert all(2**sum(w[:j]) < 3**j for w in (a, b) for j in range(1, len(w)+1))
    assert all(stats(j, b[:j])[1] for j in range(1, len(b)+1))
    assert all(stats(j, c[:j])[0] for j in range(1, len(c)))
    assert stats(12, c)[2]
    assert pair(a) == (543, 581) and itinerary(387, 1) == ((1,), 581)
    assert pair(b) == (51327, 92495)
    assert H(6, 581) == F(809, 1024) and H(7, 581) == F(2347, 2048)
    assert H(9, 92495) == F(2471, 1024)
    for w in (a, b, c):
        n = len(w)
        x, y, _, old, best, rival, key, other = stats(n, w)[3]
        assert itinerary(x, n) == (w, y)
        assert best == H(n, y) == F(branch(rival)[0], 2**sum(rival))
        assert old == H(n-1, y)
        assert key == (F(3**len(other), 2**sum(other)), F(branch(other)[0], 3**len(other)))
    print("Verified the three comparisons and the expanding prefixes.")


def cylinders():
    counts, cells = [], 0
    for n in range(2, 10):
        s = nearest(n)
        count = 0
        size = 1 << s
        for w in words(n, s):
            x, y = pair(w)
            assert itinerary(x, n) == (w, y)
            count += int(stats(n, w)[0])
            j, x0 = divmod(x, size)
            c, _ = branch(w)
            for h, p in ((0, 1), (1, 1), (2, 3), (3, 5)):
                ternary, binary = 3**h, 2**p
                z = (-c * pow(3**(n+h), -1, size*binary)) % (size*binary)
                t, xrem = divmod(ternary*z, size)
                assert xrem == x0 and t < ternary*binary and t % 2 == 1-j
                k = (t-j) % (ternary*binary)
                assert x % ternary == (-size*k) % ternary
                assert y % binary == (-3**n*k) % binary
                cells += 1
        counts.append(count)
    assert counts == [2, 3, 6, 13, 35, 77, 233, 468]
    print("Critical counts", counts, "CRT cells", cells)


def translated():
    """Compare direct orbits with translated least realizations, exactly."""
    tests = points = 0
    for n in range(2, 8):
        mid = nearest(n)
        for s in (mid-1, mid, mid+1):
            if s < n:
                continue
            period, increment = 1 << (s+1), 2*3**n
            retained = []
            for w in words(n, s):
                record, _, _, (x, y, value, old, *_) = stats(n, w)
                if record:
                    retained.append((x, y, (value-old)*2**s/3**n))
            for start, length in [(1, period), (period//2-3, period+7), (4*period+3, 11),
                                  (10**12+7, period//2+2)]:
                data = []
                for x in range(start+1-start%2, start+length, 2):
                    w, y = itinerary(x, n)
                    if sum(w) != s:
                        continue
                    value, old = F(branch(w)[0], 2**s), H(n-1, y)
                    if value == H(n, y) > old:
                        data.append((x, y, (value-old)*2**s/3**n))
                for h, p in ((0, 1), (1, 2), (2, 5)):
                    for threshold in (0, F(1, 9), F(1, 3)):
                        left = Counter((x % 3**h, y % 2**p, future(y, p-1))
                                       for x, y, g in data if g >= threshold)
                        right = Counter()
                        for x, y, g in retained:
                            if g < threshold:
                                continue
                            for j in range(start//period, (start+length-1)//period+1):
                                if start <= x + j*period < start+length:
                                    b = (y + j*increment) % 2**p
                                    right[(x + j*period) % 3**h, b, future(b, p-1)] += 1
                        assert left == right, (n, s, start, length, h, p, threshold)
                        tests += 1
                        points += sum(left.values())
    print("Translated joint tables", tests, "entries with repetition", points)


def orbit_record(n, x):
    """Accumulate the intercept without constructing a gap word."""
    y, z, s = x, F(0), 0
    for _ in range(n):
        y, z = 3*y+1, 3*z+1
        while y % 2 == 0:
            y //= 2
            z /= 2
            s += 1
    old = H(n-1, y)
    if z == H(n, y) > old:
        return s, y, z, (z-old)*2**s/3**n
    return None


@lru_cache(None)
def terminal_labels(m):
    """Invert the affine congruence for the forced one and each free string."""
    labels = {}
    for label in range(2**m):
        bits = 1 + 2*label
        c = 0
        for i in range(m+1):
            if bits >> i & 1:
                c = 3*c + 2**i
        modulus = 2**(m+1)
        d = -c*pow(3, -bits.bit_count(), modulus) % modulus
        assert d % 2 and d not in labels
        labels[d] = label
    return labels


def block(x, b, q):
    return (x >> (b-q)) % 2**q


def reconstructed(records, n, start, length, blocks, h, m, threshold):
    """Use the terminal interval (l + J_j)/K and the internal cuts of Section 9."""
    a, b = 3**h, 2**(m+1)
    labels = terminal_labels(m)
    result = {}
    for s, group in records.items():
        size = 2**s
        pieces = range(start//size, ceil((start+length)/size))
        for c, z, g in group:
            if g < threshold:
                continue
            r = -c*pow(3, -n-h, size*b) % (size*b)
            level, x0 = divmod(a*r, size)
            assert level < a*b and x0 > 0
            digits = tuple(block(-c*pow(3, -n, 2**i) % 2**i, i, q) for i, q in blocks)
            coord = F(r, size*b)
            for j in pieces:
                d = (j-level)*3**n % b
                if not d % 2:
                    continue
                lo = max(start/size-j, 0)
                hi = min((start+length)/size-j, 1)
                if F(level+lo, a*b) <= coord < F(level+hi, a*b):
                    x = x0 + size*j
                    assert x not in result and start <= x < start+length
                    residue = (j-level)*size % a
                    result[x] = s, residue, digits, labels[d], z > 1, z > 2, g
    return result


def fractional_intervals():
    """Test every start and joint label, including empty and clipped pieces."""
    tests = points = nonempty = 0
    for n in range(3, 9):
        mid = nearest(n)
        unit = 2**mid
        band = range(max(mid-1, n), mid+2)
        blocks = [(2, 1), (band[0]-1, 2)] if band[0] >= 6 else [(2, 1)]
        records = {s: [] for s in band}
        for s in band:
            for w in words(n, s):
                record, _, _, (_, _, value, old, *_) = stats(n, w)
                if record:
                    records[s].append((branch(w)[0], value, (value-old)*2**s/3**n))
        cases = [
            (F(0), F(1)), (F(1), F(1, 100)), (F(1, 5), F(19, 5)),
            (F(unit-1), F(3)), (F(3*unit-2, 3), F(unit+2, 3)),
            (F(2**91-1, 7), F(2*unit+1, 2)),
            (F(10**80)+F(11, 17), F(5*unit+13, 3)),
            (F(10**47-5), F(unit+5)), (F(unit+1), F(2*unit+1)),
        ]
        for start, length in cases:
            observed = {}
            for x in range(ceil(start), ceil(start+length)):
                if x % 2:
                    data = orbit_record(n, x)
                    if data and data[0] in band:
                        observed[x] = data
            for h, m in ((0, 0), (1, 2), (3, 4)):
                for threshold in (F(0), F(1, 19), F(1, 3)):
                    direct = {}
                    for x, (s, y, z, g) in observed.items():
                        if g >= threshold:
                            digits = tuple(block(x, i, q) for i, q in blocks)
                            direct[x] = s, x % 3**h, digits, future(y, m), z > 1, z > 2, g
                    other = reconstructed(records, n, start, length, blocks, h, m, threshold)
                    assert direct == other, (n, start, length, h, m, threshold)
                    tests += 1
                    nonempty += int(bool(direct))
                    points += len(direct)
    assert (tests, nonempty, points) == (486, 306, 25998)
    print("Fractional intervals", tests, "tables,", nonempty, "nonempty,", points,
          "entries with repetition")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rival_examples()
    cylinders()
    translated()
    fractional_intervals()
