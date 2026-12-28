"""Independent finite checks of the deterministic construction, using exact arithmetic.

Run with Python 3.9 or later, with assertions enabled. No imports from finite.py.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def letter(x):
    return (3*x+1)//2 if x & 1 else x//2


def affine(bits):
    """Return A,B,D such that the forward word is (Az+D)/B."""
    a, b, d = 1, 1, 0
    for e in bits:
        if e:
            a, d = 3*a, 3*d + b
        b *= 2
    return a, b, d


def palette(length, count):
    w = [tuple(int(i <= count and i != j) for i in range(length)) for j in range(3)]
    assert len(set(w)) == 3 and all(sum(t) == count for t in w)
    data = [affine(t) for t in w]
    assert len({d % b for _, b, d in data}) == 3
    assert all(a == 3**count and b == 2**length for a, b, d in data)
    return w


def colour(i):
    """Parity of the number of twos in the base-four expansion."""
    v = 0
    while i:
        i, r = divmod(i, 4)
        v ^= r == 2
    return v


def prescription(cells, closed):
    marks = [any(x*cells <= i+1 and i <= y*cells for x, y in closed)
             for i in range(cells)]
    return [1+colour(i) if m else 0 for i, m in enumerate(marks)]


def lift(bits):
    a, b, d = affine(bits)
    x = b + (-d * pow(a, -1, b)) % b
    orbit = [x]
    for e in bits:
        assert orbit[-1] % 2 == e
        orbit.append(letter(orbit[-1]))
    assert b <= x < 2*b and b * orbit[-1] == a*x + d
    return orbit


def windows():
    examples = [[], [(0, 1)], [(Q(1, 2), Q(1, 2))],
                [(Q(1, 3), Q(1, 3)), (Q(5, 7), Q(5, 7))],
                [(0, Q(1, 4)), (Q(2, 3), Q(5, 6))],
                [(Q(1, 7), Q(1, 7)), (Q(1, 4), Q(3, 4))]]
    count = positions = jumps = 0
    for length, odd in [(3, 2), (4, 3), (5, 4), (6, 4), (7, 5)]:
        blocks = palette(length, odd)
        for depth, closed in product(range(5), examples):
            M = 4**depth
            N = M*length
            w = prescription(M, closed)
            bits = sum((blocks[i] for i in w), ())
            orbit = lift(bits)
            count += 1
            a, b, d = affine(blocks[0])
            if length == 3:
                assert Q(d, b-a) == -10
            # Compare powers after multiplying the height inequality by length.
            # The proof's error bound is 2*length+2 at every date.
            for i, x in enumerate(orbit):
                positions += 1
                lhs = (x+1)**length
                rhs = 2**(length*(N-i))*3**(odd*i)
                f = 2**(length*(2*length+2))
                assert lhs <= f*rhs and rhs <= f*lhs
            for s in range(1, 8):
                # t=s/8. Compare H(x) to N(1+vt) by eighth powers.
                threshold = 2**(N*(8-s))*3**(odd*s*M)
                j = next((j for j in range(N, -1, -1)
                          if (orbit[j]+1)**8 <= threshold), None)
                if j is None or j == N:
                    continue
                assert orbit[j] % 2 == 1
                assert (orbit[j]+1)**8 <= threshold < (orbit[j+1]+1)**8
                jumps += 1
    print("Integer windows", count, "input/output dates", positions, "actual crossings", jumps)


def copy_tests():
    quarters = locks = 0
    for r in range(8):
        L = 4**r
        for c in range(32):
            offset = 4*c*L
            assert all(colour(offset+j) == colour(offset+L+j) for j in range(L))
            assert colour(offset+L) != colour(offset+2*L)
            quarters += 1
    # Independent search on all schedules of four blocks. Equal numerators
    # obey the same congruence on the overlap, even for negative q.
    for length, odd in [(3, 2), (4, 3), (5, 4)]:
        blocks = palette(length, odd)
        a, b, _ = affine(blocks[0])
        D = [affine(w)[2] for w in blocks]
        for q in range(-17, 18):
            if gcd(q, b) != 1:
                continue
            for y in range(-100, 101):
                legal = [j for j, d in enumerate(D) if (a*y+q*d) % b == 0]
                assert len(legal) <= 1
        for symbols in product(range(3), repeat=4):
            aa, bb, dd = affine(sum((blocks[j] for j in symbols), ()))
            for q in (1, -3, 5, -7, 9):
                y0 = (-q*dd*pow(aa, -1, bb)) % bb
                if 2*y0 > bb:
                    y0 -= bb
                Y = [y0]
                for c in symbols:
                    y, rem = divmod(a*Y[-1]+q*D[c], b)
                    assert not rem
                    Y.append(y)
                for i in range(3):
                    for j in range(i+1, 4):
                        for L in range(1, 5-j):
                            if symbols[i:i+L] == symbols[j:j+L]:
                                assert (Y[i]-Y[j]) % b**L == 0
                                if abs(Y[i]-Y[j]) < b**L:
                                    assert symbols[i:i+4-j] == symbols[j:]
                                locks += 1
    print("Quarter comparisons", quarters, "matching rational prefixes", locks)


def denominator_tests():
    count = even_end = 0
    for length, odd in [(3, 2), (5, 4)]:
        for seq in product(palette(length, odd), repeat=4):
            a, b, _ = affine(seq[0])
            D = [affine(w)[2] for w in seq]
            for p, q in product((-11, -1, 0, 1, 7), (1, 2, 3, 4, 7, 10, 24, 65)):
                z = [Q(p, q)]
                for d in reversed(D):
                    z.append((b*z[-1]-d)/a)
                z.reverse()
                common = z[0].denominator
                common //= common & -common
                for i, r in enumerate(z[:-1]):
                    assert abs(r) <= max(abs(z[-1]), Q(max(D), a-b))
                    assert (z[0].denominator*b**i) % r.denominator == 0
                    if z[-1].denominator < b**(4-i):
                        assert common % r.denominator == 0
                        count += 1
                        even_end += z[-1].denominator % 2 == 0
    print("Interior denominators", count, "with even terminal denominator", even_end)


def frequency_tests():
    total = 0
    for x in range(1, 4097):
        u = x
        minimum = x+1
        Qn = indicators = pairs = previous = 0
        for L in range(1, 65):
            y = letter(u)
            Qn += u & 1
            minimum = min(minimum, y+1)
            hit = (1 << minimum.bit_length()) < y+1
            indicators += hit
            if (u & 1) and previous:
                assert hit
                pairs += 1
            assert indicators >= pairs >= 2*Qn-L-1
            previous, u = u & 1, y
            total += 1
    assert 10**4 < 2**7*3**4
    print("Fixed-start prefixes", total)


if __name__ == "__main__":
    windows()
    copy_tests()
    denominator_tests()
    frequency_tests()
