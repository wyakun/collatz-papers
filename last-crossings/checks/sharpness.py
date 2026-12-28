"""Exact finite checks of the three-term example and the positive tolerance bound.

Run with python -B checks/sharpness.py. The symbolic samples below have bounded
degree and a finite multiplier list. No limit or unrestricted test is certified.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Assertions must be enabled")

PRIMES = (5, 7, 11, 13, 17, 19)
PHASE = (-10, -5, -7)


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def affine(bits):
    """Return the forward word (A*y+D)/B, without testing the parity of y."""
    a, b, d = 1, 1, 0
    for odd in bits:
        if odd:
            a, d = 3*a, 3*d+b
        b *= 2
    return a, b, d


def windows():
    count = steps = crossings = pairs = 0
    for p, m in product(PRIMES, range(3, 301, 3)):
        z = (2*p)**m
        cube = z**3
        n0 = 2**m*(z-10)
        orbit = [n0]
        for _ in range(2*m):
            orbit.append(step(orbit[-1]))
        count += 1
        steps += 2*m
        assert min(orbit) == orbit[m+1] < orbit[m] < orbit[-1]
        assert orbit[m] == z-10 and orbit[-1] == p**m*3**(2*m//3)-10

        # Compare the full affine prefix, computed from the actual parity
        # bits, with the closed forms. The inverse pair is (B/A,D/A).
        a, b, d = 1, 1, 0
        prefix = []
        for i, y in enumerate(orbit):
            assert b*y == a*n0+d
            prefix.append((a, b, d))
            if i < m:
                assert y % 2 == 0 and (a, b, d) == (1, 2**i, 0)
            else:
                t = i-m
                u, r = 2*t//3, PHASE[t % 3]
                assert (a, b) == (3**u, 2**(m+t))
                assert 2**t*(y-r) == z*3**u
                assert d == 10*2**m*a+r*b
                if t < m:
                    assert y % 2 == (0, 1, 1)[t % 3]
                # The straight-line bit profile exceeds H(y) by at most
                # two bits. Cube to clear the fractional exponent of 3.
                actual = (2**t*(y+1))**3
                assert actual <= cube*3**(2*t) <= 64*actual
            if i < 2*m:
                if y & 1:
                    a, d = 3*a, 3*d+b
                b *= 2

        # Strict integer levels in (H_m,H_N), with the full horizon N.
        # One parameter must work simultaneously at all of their exact dates.
        common = 2**m*z
        dates = []
        for level in range((orbit[m]+1).bit_length(), orbit[-1].bit_length()):
            threshold = 2**level
            assert orbit[m]+1 < threshold < orbit[-1]+1
            j = max(i for i, y in enumerate(orbit) if y+1 <= threshold)
            assert m <= j < 2*m and orbit[j] & 1
            assert orbit[j]+1 <= threshold < min(orbit[j+1:])+1
            assert not dates or dates[-1] < j
            aj, bj, _ = prefix[j]
            r = PHASE[(j-m) % 3]
            assert r in (-5, -7) and orbit[j]-Q(aj, bj)*common-r == 0
            dates.append(j)
        crossings += len(dates)
        for i, j in zip(dates, dates[1:]):
            ri, rj = PHASE[(i-m) % 3], PHASE[(j-m) % 3]
            a, b, d = affine(y & 1 for y in orbit[i:j])
            assert a*ri+d == b*rj
            ai, bi, di = prefix[i]
            aj, bj, dj = prefix[j]
            xi, si, xj, sj = Q(bi, ai), Q(di, ai), Q(bj, aj), Q(dj, aj)
            # Four terms in either family of observations.
            assert xi*orbit[i]-ri*xi-xj*orbit[j]+rj*xj == 0
            assert si-ri*xi-sj+rj*xj == 0
            pairs += 1
    assert (count, steps, crossings, pairs) == (600, 181800, 5152, 4566)
    print("Periodic windows", count, "steps", steps, "integer crossings", crossings,
          "adjacent crossing pairs", pairs)
    print("Crossings excluded by the single shared parameter in each window", crossings)


def words():
    count = tight = 0
    for length in range(1, 15):
        for bits in product((0, 1), repeat=length):
            a, b, d = affine(bits)
            assert (a, b) == (3**sum(bits), 2**length)
            assert 0 <= d <= 3**length-2**length
            assert (d == 0) == (not any(bits))
            assert (d == 3**length-2**length) == all(bits)
            tight += d == 3**length-2**length
            # Realize the word on an integer and verify the signed relation.
            x = b+(-d*pow(a, -1, b)) % b
            y = x
            for odd in bits:
                assert y % 2 == odd
                y = step(y)
            assert b*y-a*x-d == 0
            count += 1
    assert (count, tight) == (32766, 14)
    print("Parity words", count, "attaining the intercept bound", tight)


def gaps():
    count = omitted = 0
    for n in range(2, 15):
        for start in (7, 27, 2**n, 3**n-1):
            orbit = [start]
            for _ in range(n):
                orbit.append(step(orbit[-1]))
            for k in range(2, n+1):
                for dates in combinations(range(n), k):
                    gap, i, j = min((j-i, i, j) for i, j in zip(dates, dates[1:]))
                    assert gap*(k-1) <= n-1
                    a, b, d = affine(y & 1 for y in orbit[i:j])
                    assert b*orbit[j]-a*orbit[i]-d == 0
                    # beta = log(3)/(k-1). Exponentiate the height bound
                    # after multiplying by k-1, including equality in beta.
                    assert max(a, b, d)**(k-1) <= 3**(n-1) < 3**n
                    omitted += d == 0
                    count += 1
    assert count == 4*sum(2**n-n-1 for n in range(2, 15)) and 0 < omitted < count
    print("Date subsets at the tolerance threshold", count, "zero constants", omitted)


def expand(base, factors):
    """Multiply Laurent polynomials with integer coefficients."""
    row = {base: 1}
    for factor in factors:
        new = {}
        for powers, c in row.items():
            for shift, d in factor.items():
                target = tuple(a+b for a, b in zip(powers, shift))
                new[target] = new.get(target, 0)+c*d
        row = new
    return row


def triples(rows):
    """Check independence over Q by a nonzero minor for every pair and triple."""
    columns = sorted(set().union(*rows))
    data = [[row.get(key, 0) for key in columns] for row in rows]
    count = 0
    for i, x in enumerate(data):
        u = next(j for j, val in enumerate(x) if val)
        for j in range(i+1, len(data)):
            y = data[j]
            v = next(t for t in range(len(columns)) if x[u]*y[t] != x[t]*y[u])
            det = x[u]*y[v]-x[v]*y[u]
            for z in data[j+1:]:
                a, b = z[u]*y[v]-z[v]*y[u], x[u]*z[v]-x[v]*z[u]
                assert any(det*r != a*p+b*q for p, q, r in zip(x, y, z))
                count += 1
    return count


def common_difference(rows, terms):
    """Check two representations of a shared value by a pair of rows."""
    columns = sorted(set().union(*rows))
    values = []
    for a, b, r in terms:
        assert a in rows and b in rows
        values.append([a.get(key, 0)-r*b.get(key, 0) for key in columns])
    assert any(values[0]) and values[0] == values[1]


def sparse():
    # Two formal states Y_i=P*T_i+r_i, with P representing p^m and
    # T_i monomials in the listed prime powers. Sample signed multipliers.
    states = [{(1, 1, 0): 1, (0, 0, 0): PHASE[0]},
              {(1, 0, 1): 1, (0, 0, 0): PHASE[1]}]
    state_rows = [expand((0, a, b), factors) for a, b in product((-1, 0, 1), repeat=2)
                  for d in range(3) for factors in combinations_with_replacement(states, d)]
    # Both (Y_i-r_i)/T_i equal P, giving a four-term dependence.
    common_difference(state_rows, [(expand(base, [states[i]]), {base: 1}, PHASE[i])
                                   for i, base in enumerate(((0, -1, 0), (0, 0, -1)))])
    # Three formal pairs (X_i,C+r_i X_i), including repeated factors.
    forms = []
    for i, r in enumerate(PHASE):
        x = tuple(int(j == i+1) for j in range(4))
        forms.extend([{x: 1}, {(1, 0, 0, 0): 1, x: r}])
    pair_rows = [expand((0, 0, 0, 0), factors) for d in range(4)
                 for factors in combinations_with_replacement(forms, d)]
    common_difference(pair_rows, [(forms[2*i+1], forms[2*i], PHASE[i]) for i in range(2)])
    assert len(state_rows) == 54 and len(pair_rows) == 84
    print("Independent formal triples in finite samples, states", triples(state_rows),
          "inverse prefixes", triples(pair_rows))


if __name__ == "__main__":
    windows()
    words()
    gaps()
    sparse()
