"""Exact finite checks on the order of averaging in Sections 4 to 7.

The examples isolate identities and deterministic bounds. They do not test
a large-length threshold or estimate the admissible Fourier width.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")


def first_crossings():
    """Section 4. Use every event of the next three pair counts at once."""
    cuts, depth = 5, 3
    cases = 0
    futures = list(product(range(3), repeat=depth))
    for a, b in ((1, 3), (1, 2), (3, 4)):
        # Integer weights with denominator b^2 per pair.
        weights = ((b - a)**2, 2*a*(b - a), a*a)
        mass = lambda row: prod(weights[x] for x in row)
        for level in (1, 2, 3):
            joint, crosses = Counter(), Counter()
            for row in product(range(3), repeat=cuts + depth):
                ones = 0
                for t in range(1, cuts + 1):
                    ones += row[t - 1]
                    if 3**ones > level * 4**t:
                        joint[t, ones, row[t:t + depth]] += mass(row)
                        break
            # Form each prefix event without seeing its suffix or a later radius.
            for t in range(1, cuts + 1):
                for row in product(range(3), repeat=t):
                    if (3**sum(row) > level * 4**t and
                            all(3**sum(row[:j]) <= level * 4**j for j in range(t))):
                        crosses[t, sum(row)] += mass(row)
            assert len({t for t, _ in crosses}) > 1
            assert sum(F(n, b**(2*t)) for (t, _), n in crosses.items()) <= 1
            for (t, ones), count in crosses.items():
                for y in futures:
                    # Fill unused letters past the length-depth suffix.
                    assert joint[t, ones, y] == count * mass(y) * b**(2*(cuts - t))
                    cases += 1
    return cases


def sliding_origins():
    """Section 5. Check disjoint integer intervals without expanding huge runs."""
    cases = 0
    for k in (1, 5, 12, 64):
        T = 4**(k + 1)
        d, span = T**2, T**8
        for inv_bias in (T**10, T**10 + 1, T**13):
            B = T**4 * inv_bias
            R = B + d + span + k
            # Put a qualifying point on each side of the left boundary.
            for offset in (-1, 0, 1, span//2, span, span + 1):
                center = B + d + offset
                points = [d + span, center, center + d + span + 1]
                D = 2*(points[-1] + 1)
                lost = 0
                end = -1
                for t in points:
                    low, high = t - d - span + 1, t - d
                    assert 0 <= low <= high and high - low + 1 == span
                    assert end < low
                    end = high
                    lost += max(0, min(high + 1, B) - low)
                    for m in (max(low, B), high):
                        if B <= m <= high:
                            s = m - B
                            assert d <= t - m < d + span
                            assert s + R == m + d + span + k <= t + span + k <= 2*t <= D
                    cases += 1
                assert lost <= B
    return cases


def segment_weight(word, B, shift, frequency, density):
    """Section 6. Truncated segment weight at gamma = log 2 and h = p = 0."""
    D = len(word)//2
    if B > 8*density*D + 1 or density*D + sum(word) > B:
        return F(0)
    hits = 0
    for t in range(0, 2*D, 2):
        modulus = 3**(B - sum(word[:t]))
        phase = frequency * pow(2, -shift-t-2, modulus) % modulus
        hits += int(word[t] != word[t + 1] and 100000*min(phase, modulus-phase) > modulus)
    return F(1, 2**hits)


def entering_counts():
    """Sum the product over full words and compare with the entering maxima."""
    n, order = 16, 2
    band = (-3, -1, 1, 2, 5)
    cases = 0
    cuts = [(n - 4*D, 2*D) for D in (n//4, n//8)]
    for s in (2, 5, 9, 16):
        theta = F(s-1, n)
        def weight(word):
            return theta**sum(word) * (1-theta)**(len(word)-sum(word))

        # Integrate the unused last four bits separately. The product on
        # the first twelve bits still uses the count actually seen on entry.
        used = sum(length for _, length in cuts)
        rows = list(product((0, 1), repeat=used))
        row_mass = [weight(w) for w in rows]
        assert sum(row_mass) == 1
        envelope = [dict() for _ in cuts]
        moments = [Counter() for _ in cuts]
        direct = F(0)
        for k in band:
            tables = []
            for i, (offset, length) in enumerate(cuts):
                local = list(product((0, 1), repeat=length))
                table = {(B, w): segment_weight(w, B, offset, k, theta)
                         for B in range(s+1) for w in local}
                means = [sum(weight(w)*table[B, w] for w in local) for B in range(s+1)]
                envelope[i][k] = max(means)
                for B, mean in enumerate(means):
                    moments[i][B] += mean**order
                tables.append(table)
            split = cuts[1][0]
            actual = sum(q*tables[0][s, w[:split]]*tables[1][max(0, s-sum(w[:split])), w[split:]]
                         for w, q in zip(rows, row_mass))
            assert actual <= prod(env[k] for env in envelope)
            direct += actual
            cases += len(rows)
        L = max(max(row.values()) for row in moments)
        assert all(sum(x**order for x in env.values()) <= (s+1)*L for env in envelope)
        assert direct <= sum(prod(env[k] for env in envelope) for k in band) <= (s+1)*L
        atoms = [comb(n, j)*theta**j*(1-theta)**(n-j) for j in range(n+1)]
        assert max(atoms) == atoms[s-1] and 4*s*atoms[s-1] >= 1
    return cases


def mask_orientations():
    """Section 7. First fix the mask, then count orientations on each fibre."""
    cases = 0
    for n in range(2, 9):
        words = list(product((0, 1), repeat=n))
        for mask in words:
            pairs = [i for i in range(n-1) if mask[i:i+2] == (1, 0)]
            fixed = set(range(n)) - {j for i in pairs for j in (i, i+1)}
            fibres = defaultdict(set)
            for w in words:
                counts = tuple(w[i] + w[i+1] for i in pairs)
                cell = sum(w), tuple(w[i] for i in sorted(fixed)), counts
                orient = tuple(w[i] for i in pairs if w[i] != w[i+1])
                assert orient not in fibres[cell]
                fibres[cell].add(orient)
            for (_, _, counts), orientations in fibres.items():
                assert len(orientations) == 2**counts.count(1)
                cases += 1
    return cases


if __name__ == "__main__":
    print({"crossing atoms": first_crossings(), "sliding intervals": sliding_origins(),
           "entering counts": entering_counts(), "fixed-mask fibres": mask_orientations()})
