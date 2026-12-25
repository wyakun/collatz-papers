"""Exact finite checks for future bits and the comparison of gap laws.

No estimate of the asymptotic relative-error constant is made. The bit
comparison uses an exactly uniform odd residue, independent of the
asymptotic theorem about the endpoint distribution.
"""
from collections import Counter
from math import comb
from fractions import Fraction as Q

from fourier_rees import syr
from joint_window import read, step

if not __debug__:
    raise RuntimeError("Enable assertions. Run Python without -O or PYTHONOPTIMIZE.")


def probabilities(m):
    counts = Counter()
    words = set()
    for y in range(1, 2**(m+1), 2):
        w = read(step(y), m)[0]
        assert w == read(step(y + 2**(m+1)), m)[0]
        words.add(w)
        z, used, gaps = y, 0, []
        for t, bit in enumerate(w, 1):
            if bit:
                z, length = syr(z)
                assert length == t-used
                gaps.append(length)
                used = t
                counts[tuple(gaps)] += 1
    assert len(words) == 2**m
    assert len(counts) == 2**m - 1
    for a, k in counts.items():
        assert k == 2**(m-sum(a))
    return len(counts)


def tails():
    checks = 0
    for j in range(1, 51):
        # The exact fair-bit model tail is the probability of fewer
        # than j ones in m trials.
        for m in (4*j, 4*j+1, 5*j, 7*j):
            tail = Q(sum(comb(m, t) for t in range(j)), 2**m)
            assert tail <= Q(9, 10)**m
            for L in (m+1, m+5):
                ratio = Q(1, 2**L) / (Q(1, 3)**j * Q(2, 3)**(L-j))
                assert ratio == 2**j * Q(3, 4)**L <= Q(9, 10)**m
            checks += 1
        for L in range(j, (15*j)//8 + 1):
            ratio = Q(1, 2**L) / (Q(8, 15)**j * Q(7, 15)**(L-j))
            assert ratio == Q(15, 16)**j * Q(15, 14)**(L-j) <= Q(997, 1000)**j
            checks += 1
    return checks


def decrease():
    assert Q(997, 1000)**256 < Q(1, 2)
    assert 2 < Q(6, 5)**5
    assert Q(18, 5)**8 <= 2**15 * Q(99, 100)**8
    assert Q(4) / (1-Q(997, 1000)) < 1400
    checks = 0
    large = 0
    # The final large-start cases go past the point where the bound
    # 2*(99/100)^j becomes strictly smaller than one.
    for bits in (14, 71, 110, 157):
        for k in range(1, 2000, 2):
            y = 2**bits + k
            z, L = y, 0
            for j in range(1, bits+1):
                z, a = syr(z)
                L += a
                if 8*L >= 15*j:
                    assert 120**j * z <= 2*99**j * y
                    checks += 1
                    if 2*99**j < 100**j:
                        assert 2**j * z**5 < y**5
                        large += 1
    assert large
    return checks, large


if __name__ == "__main__":
    print("future atoms", sum(probabilities(m) for m in range(14)))
    print("tail and change-of-mean bounds", tails())
    print("deterministic bounds and strict decreases", *decrease())
