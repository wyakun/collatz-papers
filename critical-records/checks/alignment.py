"""Finite checks of the local alignment and translated digit counts.

Uses the independent finite recursion in integers.py.
No numerical probabilities or asymptotic estimates are tested here.
"""

from collections import Counter
from fractions import Fraction as Q

from integers import branch, future, itinerary, nearest, pair, stats, winners, words


def bit_path(x, d):
    out = [(x, 0, 0)]
    c = ones = 0
    for i in range(d):
        b = x % 2
        c = 3**b * c + (b << i)
        ones += b
        x = (3**b * x + b) // 2
        out.append((x, ones, c))
    return out


def inverse(y, w):
    for a in reversed(w):
        y, rem = divmod((y << a) - 1, 3)
        assert rem == 0 and y % 2 == 1
    return y


def align(w, rival, totals):
    n, S = len(w), sum(w)
    X, y = pair(w)
    full = bit_path(X, S)
    numerator = branch(w)[0]
    gain = Q(3**n, 1 << S)
    intercept = Q(numerator, 1 << S)
    exp_B = max(Q(1 << sum(w[:i]), 3**i) for i in range(n+1))
    assert intercept / gain <= n * exp_B / 3
    for k in range(1, len(rival) + 1):
        l = n - k
        p, V, D = w[:l], w[l:], rival[-k:]
        x, z = full[sum(p)][0], inverse(y, D)
        r = sum(V) - sum(D)
        d, e = 1 + max(r, 0), 1 + max(-r, 0)
        u = sum(p) + r
        s = sum(p) + d
        assert s - u == e and s <= S
        # Lemma 7.1. The first shift can be fractional even though
        # the later shift at a common cut is always an integer.
        c_D, duration = branch(D)
        gain_D = Q(3**k, 1 << duration)
        ratio = gain_D / gain
        scale = Q(2)**r
        assert ratio == scale * Q(1 << sum(p), 3**l)
        delta = (branch(V)[0] - scale * c_D) / 3**k
        assert delta == scale * z - x
        assert delta.denominator == 2**max(-r, 0)
        assert numerator == 3**k * branch(p)[0] + 2**sum(p) * (scale*c_D + 3**k*delta)
        # Given the intercept bound, using the actual gain ratio as
        # beta tests the strongest bound permitted by the inequality.
        if Q(c_D, 1 << duration) <= intercept + gain_D/3:
            assert abs(delta) <= scale * (n*exp_B/(3*ratio) + Q(1, 3))
            totals["fine bound"] += 1
            totals["fine r<0"] += r < 0
            totals["fine r=0"] += r == 0
            totals["fine r>0"] += r > 0
        E = (z << d) - (x << e)
        assert E == 2**e * delta
        xx, i, cx = bit_path(x, d)[-1]
        other = bit_path(z, sum(D))
        zz, j, cz = other[e]
        B = 3**i * zz - 3**j * xx
        assert 2**(d+e) * B == 3**(i+j)*E + 3**i*2**d*cz - 3**j*2**e*cx
        assert abs(B) <= 3**(d+e) * (abs(E) + 2)
        assert j-i == l + j - full[s][1]
        totals["aligned"] += 1
        totals["r<0"] += (r < 0)
        totals["r=0"] += (r == 0)
        totals["r>0"] += (r > 0)
        v, beta = j-i, Q(B, 3**i)
        for t in range(s, S+1):
            xt, a, c = full[t]
            zt, a2, _ = other[t-u]
            b, b2 = xt % 2, zt % 2
            assert v == l+a2-a and zt == Q(3)**v * xt + beta
            assert beta.denominator % 2 and beta.numerator % 2 == (b != b2)
            rem, rem2 = n-a, n-a-v
            assert 0 <= rem2 <= n and a+v >= 0
            ct = (y << (S-t)) - 3**rem2 * zt
            assert branch(w)[0] == 3**rem*c + 2**t*(ct+3**rem2*beta)
            # The signed displacement for a fresh suffix is integral.
            displacement = 3**rem2 * beta
            assert displacement.denominator == 1
            if v <= 0:
                assert rem2 == rem - v
                totals["signed shifts"] += 1
                totals["negative shifts"] += displacement < 0
            totals["cuts"] += 1
            totals["v<0"] += (v < 0)
            v += b2-b
            beta = (3**b2 * beta + b2 - Q(3)**v*b)/2


def comparisons():
    totals = Counter()
    for n in range(2, 10):
        for w in words(n, nearest(n)):
            best = stats(n, w)[3][5]
            if best and best != w:
                align(w, best, totals)
    w = (2, 1, 2, 1, 2, 1, 4, 2, 1, 1, 2, 1)
    assert stats(12, w)[2]
    align(w, stats(12, w)[3][5], totals)
    assert all(totals[key] for key in ("r<0", "r=0", "r>0", "v<0", "negative shifts"))
    assert all(totals[key] for key in ("fine r<0", "fine r=0", "fine r>0"))
    print("Local alignment including a same-length veto", dict(totals))


def interval_tests():
    tables = entries = 0
    for n in range(4, 8):
        mid = nearest(n)
        cuts = (2, mid - 2)
        for s in range(mid-1, mid+2):
            assert cuts[-1] < s
            N, M = 1 << s, 3**n
            rows = []
            for w in words(n, s):
                ok, _, _, (x, y, intercept, old, *_) = stats(n, w)
                if ok:
                    j, x0 = divmod(x, N)
                    rows.append((x0, y-j*M, (intercept-old)*N/M, j))
            for start, length in [(0, 2*N+3), (N-2, N+7), (10**13+5, N//2+1)]:
                actual = []
                for x in range(start+1-start%2, start+length, 2):
                    w, y = itinerary(x, n)
                    if sum(w) != s:
                        continue
                    h, prev = winners(n, y%M)[0], winners(n-1, y%(M//3))[0]
                    if Q(branch(w)[0], N) == h > prev:
                        actual.append((x, y, (h-prev)*N/M))
                for threshold in (0, Q(1, 9), Q(1, 3)):
                    for h, m in [(0, 0), (2, 3), (1, 5)]:
                        def digits(x):
                            return tuple((x >> (b-1)) & 1 for b in cuts)
                        lhs = Counter((digits(x), x%3**h, future(y, m))
                                      for x, y, g in actual if g >= threshold)
                        rhs = Counter()
                        for x0, y0, g, j in rows:
                            if g < threshold:
                                continue
                            for tile in range(start//N, (start+length-1)//N + 1):
                                x, y = x0 + tile*N, y0 + tile*M
                                if tile%2 == j and start <= x < start+length:
                                    assert y % 2 == 1
                                    rhs[digits(x0), x%3**h, future(y % 2**(m+1), m)] += 1
                        assert lhs == rhs
                        tables += 1
                        entries += sum(lhs.values())
    print("Translated tables including two internal bits", tables, "entries with repetition", entries)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    comparisons()
    interval_tests()
