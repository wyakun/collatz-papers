"""Exact checks of the example and the swap and of the terminal decomposition."""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def itinerary(x, depth):
    assert x % 2
    gaps = []
    for _ in range(depth):
        x = 3*x + 1
        a = (x & -x).bit_length()-1
        x >>= a
        gaps.append(a)
    return tuple(gaps), x


@lru_cache(None)
def table(r, residue):
    if r == 0 or residue % 3 == 0:
        return Fraction(0)
    return max((1+3*table(r-1, ((residue << a)-1)//3 % 3**(r-1))) / (1 << a)
               for a in range(1, r+3) if (residue << a) % 3 == 1)


def H(r, y):
    return table(r, y % 3**r)


def numerator(bits):
    c = 0
    for i, bit in enumerate(bits):
        if bit:
            c = 3*c+(1 << i)
    return c


def intercept(gaps):
    w = ''.join('1'+'0'*(a-1) for a in gaps)
    return Fraction(numerator(tuple(map(int, w))), 1 << len(w))


def examples():
    A = (2, 1, 2, 1, 2, 1, 4, 2, 1, 1, 2, 1)
    D = (1, 1, 1, 1, 1, 1, 1, 2, 3, 1, 1, 3)
    x, y = 1366009, 692327
    assert itinerary(x, 12) == (A, y)
    assert itinerary(170751, 12) == (D, y)
    assert itinerary(x, 11)[1] == 461551
    for i in range(1, 12):
        gaps, z = itinerary(x, i)
        assert H(i-1, z) < H(i, z) == intercept(gaps)
    assert H(10, 461551) == Fraction(298829, 131072)
    assert H(11, 461551) == Fraction(1254365, 524288)
    assert H(11, y) == Fraction(1027559, 262144)
    assert H(12, y) == intercept(D) == Fraction(602353, 131072)
    assert H(11, y) < intercept(A) == Fraction(4287383, 1048576) < H(12, y)
    assert itinerary(33, 3) == ((2, 2, 1), 29)
    assert H(2, 29) < H(3, 29) == intercept((2, 2, 1))
    assert itinerary(61, 3) == ((3, 1, 1), 53)
    assert intercept((3,)) < Fraction(1, 4)
    print("Example 2.5, all proper prefixes and the swap in Section 6 passed")


def residue(exponent, b, c):
    return -pow(3, -exponent, 1 << b) * c % (1 << b)


def terminal():
    total = 0
    for length in range(1, 10):
        for w in product((0, 1), repeat=length):
            k = sum(w)
            later = (k+3) % 5
            shift = 17-13*k
            for b in (1, length, length+2):
                for m in range(min(length, b)):
                    p, q, tail = w[:m], w[m:b], w[b:]
                    s = sum(q)
                    a = later+sum(tail)
                    ext = shift+3**(s+a)*numerator(p)
                    c = shift+3**later*numerator(w)
                    for h in (0, 2, 9):
                        lhs = residue(k+later+h, b, c)
                        local = residue(sum(p)+s+h, b-m, numerator(q))
                        rhs = residue(k+later+h, b, ext)+(local << m)
                        assert lhs == rhs % (1 << b)
                        total += 1
    print("Terminal decompositions including signed shifts and final padding", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    examples()
    terminal()
