"""Integer checks for Joint Residue Laws for Collatz Words and Two Conjectures of Rees.

Enumerate short words, reconstruct frequencies in both directions, and
verify observations, nearby totals and the finite grid transfer. Larger examples
use a reproducible random seed. These tests check finite equalities and
bounds and make no estimate of the asymptotic constants. Python 3.10+.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions. Run Python without -O or PYTHONOPTIMIZE.")
tot = Counter()
rng = Random(63131)


def balanced(x, m):
    x %= m
    return x if 2 * x <= m else x - m


def syr(x):
    assert x > 0 and x & 1
    y = 3 * x + 1
    v = (y & -y).bit_length() - 1
    return y >> v, v


def gaps(w):
    assert w[0] == 1
    a = [i for i in range(len(w)) if w[i]] + [len(w)]
    return tuple(y - x for x, y in zip(a, a[1:]))


@lru_cache(maxsize=50000)
def word_data(w):
    S, s = len(w), sum(w)
    N, M = 1 << S, 3 ** s
    Z = W = B = 0
    i = 0
    for j, x in enumerate(w):
        if not x:
            continue
        i += 1
        C, D = 3 ** i, 1 << (S - j)
        x1 = pow(2, -(S - j), C)
        x2 = (-pow(3, -i, D)) % D
        assert D * x1 - C * x2 == 1
        Z += (1 << j) * x2
        W += (M // C) * x1
        B += (1 << j) * (M // C)
    return N, M, B, Z, W


def smallest_check(w, direct):
    S, s = len(w), sum(w)
    N, M, B, Z, W = word_data(w)
    n, u = Z % N, W % M
    assert n & 1 and 0 < u < M
    assert n == (-B * pow(M, -1, N)) % N and u == B * pow(N, -1, M) % M
    assert N * W - M * Z == N * u - M * n == B
    assert Z // N == W // M < s
    if Z >= N:
        tot["carry-present"] += 1
    # Follow the shortcut orbit directly.
    x = n
    for a in w:
        assert x % 2 == a
        x = (3 * x + 1 if a else x) // 2
    assert x == u
    y = n + (not u & 1) * N
    odd_y = u + (not u & 1) * M
    e = gaps(w)
    if direct is not None:
        assert direct[e] == y
        tot["minimality-brute"] += 1
    for t in e:
        y, j = syr(y)
        assert t == j
    assert y == odd_y and y & 1
    if not u & 1:
        tot["even-u"] += 1
    # Compare (4.1.1) with W, then test the finite cover in Corollary 8.2.
    # The translate index is in [0,s] even at p = 0.
    translate = W // M + 1 - int(u % 2 == 0)
    assert 0 <= translate <= s and W == odd_y + (translate - 1) * M
    for p in range(9):
        Y = 0
        for i, L in enumerate((S - j for j, a in enumerate(w) if a), 1):
            bits = (-pow(3, -i, 2 ** (L + p))) % 2 ** (L + p)
            Y -= M * (bits >> L)
        P = 1 << p
        assert (W - Y) % P == 0
        assert Y % P == (odd_y % P + M * (translate + P - 1)) % P
        tot["digit-sums"] += 1
        tot["digit-differs-from-u"] += int((Y - u) % P != 0)
        tot["digit-differs-from-y"] += int((Y - odd_y) % P != 0)
    tot["words"] += 1


def small_lookup(S):
    # Enumerate every odd start below 2^(S+1) and require exactly one for
    # each prescribed list of complete valuations totalling exactly S.
    d = {}
    for a in range(1, 2 << S, 2):
        t = 0
        x = a
        e = []
        while t < S:
            x, j = syr(x)
            e.append(j)
            t += j
        if t == S:
            assert tuple(e) not in d
            d[tuple(e)] = a
    assert len(d) == 1 << (S - 1)
    return d


def check_lift(w, h, p, all_chars):
    N, M, B, Z, W = word_data(w)
    n, u = Z % N, W % M
    H, P, K = 3 ** h, 1 << p, 3 ** h << p
    a = (-n * pow(N, -1, H)) % H
    b = (-u * pow(M, -1, P)) % P
    t = a + H * ((b - a) * pow(H, -1, P) % P)
    v, r = divmod(n + N * t, H)
    y, s = divmod(u + M * t, P)
    assert r == s == 0
    assert v == (-pow(M * H, -1, N * P) * B) % (N * P)
    assert y == pow(N * P, -1, M * H) * B % (M * H)
    assert N * P * y - M * H * v == B
    assert (v * K) // (N * P) == t == (y * K) // (M * H)
    assert (H * v) % N == n and (P * y) % M == u
    chars = (
        product(range(H), range(P))
        if all_chars
        else [(rng.randrange(H), rng.randrange(P))]
    )
    seen = set()
    for i, j in chars:
        zeta = (i * N * P + j * M * H) % K
        assert zeta not in seen
        seen.add(zeta)
        for r0 in (1, 2, 3, 7):
            d = balanced(r0 * zeta, K)
            # Compare both enlarged coordinates after multiplying away denominators.
            assert (r0 * N * (i * P * Z + j * H * W) + d * H * v - d * Z) % (K * N) == 0
            assert (r0 * M * (i * P * Z + j * H * W) + d * P * y - d * W) % (K * M) == 0
            tot["phase-identities"] += 1
    if all_chars:
        assert len(seen) == K
    tot["larger-moduli"] += 1


def check_swaps(w):
    N, M, B, Z, W = word_data(w)
    S, s = len(w), sum(w)
    used = []
    for j in range(1, S - 1):
        if w[j : j + 2] != (1, 0):
            continue
        i = sum(w[:j]) + 1
        L = S - j
        U = balanced(pow(2, -L, 3 ** i), 3 ** i)
        V = balanced(-pow(3, -i, 1 << L), 1 << L)
        w1 = w[:j] + (0, 1) + w[j + 2 :]
        N1, M1, B1, Z1, W1 = word_data(w1)
        assert (N1, M1) == (N, M)
        assert (1 << L) * U - 3 ** i * V == 1
        assert (B1 - B, Z1 - Z, W1 - W) == (3 ** (s - i) << j, V << j, 3 ** (s - i) * U)
        assert abs(Z1 - Z) * 2 < N and abs(W1 - W) * 2 < M
        used.append((j, Z1 - Z, W1 - W))
        tot["raw-swaps"] += 1
    if len(used) > 1:
        u = list(w)
        for j, _, _ in used:
            u[j : j + 2] = [0, 1]
        _, _, _, Z2, W2 = word_data(tuple(u))
        assert Z2 - Z == sum(a for _, a, _ in used)
        assert W2 - W == sum(b for _, _, b in used)
        tot["disjoint-swap-sets"] += 1


def cuts(word, reverse, complete):
    """Proposition on two records, with a possible unpaired end letter."""
    w = word[::-1] if reverse else word
    n = len(w) // 2
    U, V = (3, 4) if reverse else (4, 3)
    right = [w[2 * j :] for j in range(n + 1)]
    A = [3 ** sum(v) if reverse else 2 ** len(v) for v in right]
    B = [2 ** len(v) if reverse else 3 ** sum(v) for v in right]
    L, h = A[0], n // 2
    assert U * A[-1] * V <= 36
    residues = range(L) if complete else {0, 1 % L, L - 1, rng.randrange(L)}
    counts, seen = Counter(), set()
    for k in residues:
        Z = [balanced(k * b * pow(V, -1, a), a) for a, b in zip(A, B)]
        W = [balanced(k * b, U * a) for a, b in zip(A, B)]
        for a, b, z, v in zip(A, B, Z, W):
            assert balanced(V * z, a) == balanced(k * b, a) == balanced(v, a)
        d, e = [], []
        for j in range(n):
            u, v = A[j] // A[j + 1], B[j] // B[j + 1]
            l, r = divmod(v * Z[j + 1] - Z[j], A[j + 1])
            f, g = divmod(W[j] - v * W[j + 1], U * A[j + 1])
            assert r == g == 0
            d.append(l)
            e.append(f)
            if w[2 * j] != w[2 * j + 1]:
                assert (u, v) == (U, V) and Z[j] == W[j + 1]
                # Evaluate the actual affine difference independently.
                j0 = len(w) - 2 * j - 2 if reverse else 2 * j
                new = word[:j0] + word[j0 : j0 + 2][::-1] + word[j0 + 2 :]
                delta = abs(word_data(new)[2] - word_data(word)[2])
                assert balanced(k * delta, L) == Z[j] * (L // A[j])
                tot["two-readings"] += 1
        key = (tuple(d[:h]), tuple(e[h:]))
        counts[key] += 1
        assert counts[key] <= U * A[-1] * V
        label = V * (A[h] - 2 * Z[h]) // (2 * A[h])
        assert 0 <= label < V
        extra = (k % (U * A[-1]), label)
        assert (key, extra) not in seen
        seen.add((key, extra))
        # Recover the right numerator then the unique centered left value.
        value = balanced(extra[0] * B[-1], U * A[-1])
        for j in reversed(range(h, n)):
            value = (B[j] // B[j + 1]) * value + e[j] * U * A[j + 1]
        assert value == W[h]
        lbound = 2 * value + 2 * A[h] * label - V * A[h]
        # label = floor(V/2 - (value/A[h] - lift)) fixes the unique lift.
        lift = -(-lbound // (2 * A[h]))
        z, r = divmod(value - lift * A[h], V)
        assert r == 0 and z == Z[h]
        for j in reversed(range(h)):
            z = (B[j] // B[j + 1]) * z - d[j] * A[j + 1]
        assert (z * V * pow(B[0], -1, L)) % L == k
        tot["recovered-frequencies"] += 1


def representatives(i, L):
    U = balanced(pow(2, -L, 3 ** i), 3 ** i)
    V = balanced(-pow(3, -i, 1 << L), 1 << L)
    assert (1 << L) * U - 3 ** i * V == 1
    return U, V


def check_trials():
    """Odd representatives and the 30-letter witnesses, including the boundary rank."""
    tests = [(i, L) for i in range(29, 34) for L in range(2, 210)]
    tests.extend((rng.randrange(29, 180), rng.randrange(2, 700)) for _ in range(300))
    for i, L in tests:
        U, V = representatives(i, L)
        for bit in (0, 1):
            u, v = representatives(i - bit, L + 1)
            q, r = divmod(2 * u - U, 3 ** (i - bit))
            assert r == 0 and v == 3 ** bit * V + (1 << L) * q
            if not U % 2:
                assert 2 * abs(u) <= abs(U)
            elif bit == 0 and V % 3 == 0:
                assert v % 3
        if abs(U) * 100000 <= 3 ** i:
            continue
        # The offset uses a string of ones and possibly a final zero.
        j, t = next(
            (j, t)
            for t in range(28)
            for j in (t, t - 1)
            if j >= 0 and representatives(i - j, L + t)[0] % 2
        )
        for binary in (True, False):
            k = t
            if not binary and representatives(i - j, L + k)[1] % 3 == 0:
                k += 1
            word = (1,) * j + (0,) * (k - j) + (1,) + (0,) * (29 - k)
            assert len(word) == 30 and k <= 28 and word[k : k + 2] == (1, 0)
            u, v = representatives(i - sum(word[:k]), L + k)
            assert u % 2 if binary else v % 3
            if U % 2:
                assert sum(word) == 1
                tot["single-one-witnesses"] += 1
            tot["selected-pairs"] += 1


def count_windows(word):
    """Compare positions and ranks with no reliance on the cutoff convention."""
    m = len(word) - 1
    left = [j for j in range(1, m) if word[j] != word[j + 1]]
    right = word[1:][::-1]
    mask = [rng.randrange(2) for _ in right]
    ranks = [sum(word[:j]) + 1 for j in left]
    for j, i in zip(left, ranks):
        assert sum(word) - sum(right[: m - 1 - j]) == i
    for binary in (True, False):
        active = set()
        scores = set()
        for j, i in zip(left, ranks):
            t = m - 1 - j
            u, v = representatives(i, t + 2)
            if mask[t : t + 2] == [1, 0] and (u % 2 if binary else v % 3):
                active.add(t)
            if abs(u) * 100000 > 3 ** i:
                scores.add(t)
        wins = bonus = 0
        for t in range(m - 29):
            wins += any(j in active for j in range(t, t + 29))
            i = sum(word) - sum(right[:t])
            bonus += i >= 29 and t in scores
        assert wins <= 30 * len(active)
        for parity in (0, 1):
            good = [i for j, i in zip(left, ranks) if j % 2 == parity]
            assert len(good) == len(set(good))
            assert sum((m - 1 - t) % 2 == parity for t in scores) <= bonus + 60
        tot["window-counts"] += 1


E = 100000


def shift_family(d, K, radius):
    # State at the start of 2d zero increments, for the reference
    # total, is 4^(2d-1)*V + noise. All phases retain exact numerators.
    T = 2 * d - 1
    b = rng.randrange(radius + 1)
    V = 3 ** b * rng.choice([1, 2, 5, 7, 10, 11]) * (1 + 12 * rng.randrange(1, 100))
    noise_den = 3 ** 50
    noise = rng.choice([-1, 1]) * rng.randrange(1, 999)
    R = 4 ** T * V * noise_den + noise
    p = [0]
    for _ in range(K):
        p.append(p[-1] + rng.choice((0, 0, 1, 2)))
    for j in range(2 * d):
        assert abs(balanced(R, noise_den * 4 ** j)) * E <= noise_den * 4 ** j
    assert abs(balanced(R, noise_den * 4 ** (T + 1))) * E > noise_den * 4 ** (T + 1)
    for step in range(-radius, radius + 1):
        Rr = R * 3 ** max(0, step)
        D = noise_den * 3 ** max(0, -step)
        zprev = balanced(Rr, D * 4 ** T)
        if step < 0:
            h = -step
            r, rem = divmod(zprev - noise, noise_den * 4 ** T)
            assert not rem and abs(r) < 3 ** h
            assert (V - r) % 3 ** h == 0
        else:
            r = 0
            assert zprev == noise * 3 ** step
        if r:
            white = 0
            maxblack = run = 0
            for k in range(d):
                z = balanced(Rr, D * 4 ** (T - k))
                s = balanced(4 ** k * r, 3 ** h)
                assert s
                assert (z - (s * noise_den * 4 ** (T - k) + noise)) % (
                    D * 4 ** (T - k)
                ) == 0
                if E * abs(z) <= D * 4 ** (T - k):
                    run += 1
                    maxblack = max(maxblack, run)
                    assert E * abs(s) <= 2 * (3 ** h)
                else:
                    white += 1
                    run = 0
            assert maxblack <= 1 + h
            assert white >= d // (h + 2) - 1
            tot["negative-nonzero"] += 1
        else:
            assert abs(zprev) * E < D * 4 ** T
            v1 = (V * pow(3, step, 4 ** (K + 1))) % 4 ** (K + 1)
            v2 = ((Rr - zprev) // (D * 4 ** T)) % (4 ** (K + 1))
            assert v1 == v2 and v1 % 4
            for i in range(K + 1):
                scale = D * 4 ** (T + 1 + i)
                z = balanced(Rr * 3 ** p[i], scale)
                predicted = (zprev + D * 4 ** T * v1) * 3 ** p[i]
                assert (z - predicted) % scale == 0
                if i == 0:
                    assert abs(z) * E > scale
                c = balanced(3 ** p[i] * v1, 4 ** (i + 1))
                if abs(c) * E > 2 * 4 ** (i + 1):
                    assert abs(z) * E > scale
                tot["post-formula"] += 1
            tot["negative-zero" if step < 0 else "nonnegative"] += 1



def grid(initial, e, k, increments):
    """List (centered numerator, modulus) including the final state."""
    out, power = [], initial
    for j in range(len(increments) + 1):
        N = 3 ** max(0, power)
        out.append((balanced(k * pow(2, -e - 2 * j, N), N), N))
        if j < len(increments):
            power -= increments[j]
    return out


def white(point):
    x, m = point
    return E * abs(x) > m


def check_radius():
    """Recover the internal carries from the sum of the lifts."""
    from fractions import Fraction
    for _ in range(120):
        H = rng.randint(3, 24)
        inc = [rng.randint(0, 2) for _ in range(3 * H)]
        u, e = rng.randint(0, 110), rng.randint(0, 11)
        # Include saturated grids, zero, real exits and binary exits.
        mod = 3**u
        freqs = [0, 1, -1, rng.randrange(mod)]
        freqs += [(1 << (2 * j + e)) * m for j in range(H) for m in (-1, 1, 5)]
        records = set()
        for k in freqs:
            pts = grid(u, e, k, inc)
            carries = []
            for j, ((x, N), (y, M)) in enumerate(zip(pts, pts[1:])):
                m, rem = divmod(4 * y - x, M)
                assert not rem and abs(m) <= 9 and N // M in (1, 3, 9)
                if not (white(pts[j]) or white(pts[j + 1])):
                    assert not m
                carries.append(m)
            start, price = 0, 1
            while start < H:
                U = pts[start][0]
                L = next((i for i in range(H - start) if white(pts[start + i])), None)
                if L is None:
                    assert not any(carries[start : H - 1])
                    break
                for i in range(L):
                    assert U == 4**i * pts[start + i][0]
                lifts = []
                for r in range(L * 2 + 1):
                    x, N = pts[start + r]
                    b, rem = divmod(U - 4**r * x, 4**r * N)
                    if rem or abs(b) > r + 1 or r == 2 * L:
                        break
                    lifts.append(b)
                assert L <= r <= 2 * L and len(lifts) == r
                h = (r + 1).bit_length() - 1
                length = r + 1 + h
                assert start + length <= 3 * H
                if U % (4**r):
                    # A real first white can precede the first invisible point.
                    assert r > 0 and U % (4 ** (r - 1)) == 0
                    if L < r:
                        tot["white-before-binary-radius"] += 1
                    tot["binary-radii"] += 1
                else:
                    # Compare to a real lift even beyond exhaustion.
                    a = 0
                    for j in range(r + 1):
                        den = pts[start][1] * 4**j
                        n = U * 3**a
                        x, N = pts[start + j]
                        assert balanced(n, den) * N == x * den
                        assert (E * abs(balanced(n, den)) > den) == white((x, N))
                        if j < L:
                            assert E * abs(n) <= den
                        if j == L:
                            assert E * abs(n) > den
                        if j < r:
                            a += inc[start + j]
                    tot["real-radii"] += 1
                # Reconstruct the lifts from their sum without consulting U.
                # Each lift increases with the entering numerator.
                def vector(z):
                    result = []
                    for i in range(r):
                        N = pts[start + i][1]
                        v = z * 4 ** (r - 1 - i)
                        result.append((v - balanced(v, N)) // N)
                    return result
                lo, hi = -pts[start][1], pts[start][1]
                while lo < hi:
                    mid = (lo + hi) // 2
                    if sum(vector(mid)) < sum(lifts):
                        lo = mid + 1
                    else:
                        hi = mid
                assert vector(lo) == lifts
                for i in range(r - 1):
                    m = pts[start + i][1] // pts[start + i + 1][1]
                    assert carries[start + i] == m * lifts[i] - 4 * lifts[i + 1]
                assert grid(max(0, u - sum(inc[:start])), e + 2 * start, k,
                            inc[start : start + length]) == pts[start : start + length + 1]
                price *= r + 2
                start += length
            for j in range(H - 1):
                assert not carries[j] or j + 2 <= price**2
            records.add((price, tuple(carries[: H - 1])))
            tot["radius-records"] += 1
        assert sum(Fraction(1, price**21) for price, _ in records) <= 2


def check_sparse():
    """Compare exact binomial masses and test a very long zero run symbolically."""
    from math import comb
    for T in (4, 8, 16):
        # It suffices for the comparison lemma that n*p >= 4*T^2.
        for q in (2, 3, 8):
            n = 4 * q * T**2
            weights = [1]
            for j in range(1, n + 1):
                weights.append(weights[-1] * (n - j + 1) * (q - 1) // j)
            weights.reverse()  # Common denominator q**n for p = 1/q.
            assert sum(weights) == q**n
            for j in (0, n // q, n):
                assert weights[j] == comb(n, j) * (q - 1) ** (n - j)
            for a, mass in enumerate(weights):
                direction = 1 if q * a <= n else -1
                for j in range(T):
                    b = a + direction * j
                    assert 0 <= b <= n and mass <= 2 * weights[b]
                tot["binomial-rows"] += 1

    # Build a genuinely sparse test with 4*W < K, without enumerating
    # T^2 zero pairs. At the preceding point U = X and the modulus is
    # 3^(u-a). All earlier numerators are 4^j X, 0 <= j < d.
    for K in (33, 40, 56):
        T = 4 ** (K + 1)
        d, a0 = T**2, 2 * T
        u = a0 + 2 * T + 2 * d + 4 * (K + 1) + 20
        for sign in (-1, 1):
            X = balanced(-sign * pow(3, u - a0, T), T)
            assert X % 4 and E * abs(X) < 3 ** (2 * (K + 1) + 12)
            # For |a-a0| <= 2T the exponent below pays for the
            # 4^(d-1) multiplier, all later tests and strict rounding.
            assert u - a0 - 2 * T >= 2 * d + 4 * (K + 1) + 12
            for delta in (0, 1, -1, 11, -11, 2 * T, -2 * T, rng.randint(-T, T)):
                v = u - (a0 + delta)
                z = (sign * pow(3, delta, T)) % T
                assert (X + pow(3, v, T) * z) % T == 0
                hits = count = 0
                for i in range(K + 1):
                    den = 4 ** (i + 1)
                    y = balanced(z, den)
                    assert (X + pow(3, v, den) * y) % den == 0
                    # Compare |y + X/3^v| / den to the threshold.
                    # E*|X|/3^v < 1 and E*|y| cannot equal den.
                    assert E * abs(y) != den
                    count += E * abs(y) > den
                    hits += E * abs(y) > 2 * den
                    if i == 0:
                        assert count == 1
                assert hits <= count
                if delta == 0:
                    assert count == 8 and 4 * count < K
                    tot["sparse-trigger"] += 1
                tot["neighboring-totals"] += 1


def check_initial_states():
    """Preserve threshold equalities when replacing a real start by a grid."""
    from fractions import Fraction
    D = 6
    # Each pair (j,A) below is attained by some word.
    inputs = [(j, a) for j in range(D + 1) for a in range(2 * j + 1)]
    cases = [(Fraction(1, 2), 13), (Fraction(0), 0)]
    cases += [(Fraction(sign * 4**j, E), 0) for j in range(D + 1)
              for sign in (1, -1)]
    cases += [(Fraction(rng.randint(-499999, 500000), 10**6),
               rng.randrange(4**D)) for _ in range(70)]
    for x, kappa in cases:
        c = []
        equal = set()
        for j, a in inputs:
            n = x.numerator * 3**a + x.denominator * (kappa * 3**a % (4**j))
            m = x.denominator * 4**j
            z = balanced(n, m)
            if E * abs(z) == m:
                equal.add(1 if z > 0 else -1)
            c.append(E * abs(z) > m)
        assert len(equal) <= 1
        tot["boundary-states"] += bool(equal)
        u = 60
        N = 3**u
        # Choose the prescribed congruence class on the correct side.
        X = (x.numerator * N) // x.denominator
        X -= (X + kappa * N) % (4**D)
        if -1 in equal:
            X += 4**D
        assert -N < 2 * X <= N and (X + kappa * N) % (4**D) == 0
        for (j, a), expected in zip(inputs, c):
            M = 3 ** (u - a)
            assert white((balanced(X * pow(4, -j, M), M), M)) == expected
            tot["approximated-grid-points"] += 1
    assert tot["boundary-states"] >= 2 * (D + 1)


def run():
    for S in range(1, 15):
        brute = small_lookup(S)
        for x in product(range(2), repeat=S - 1):
            w = (1,) + x
            smallest_check(w, brute)
            check_swaps(w)
            for h, p in product(range(3), range(4)):
                check_lift(w, h, p, S <= 10)
    assert tot["minimality-brute"] == (1 << 14) - 1
    assert tot["digit-sums"] == 9 * tot["minimality-brute"]
    assert tot["digit-differs-from-u"] > 0 and tot["digit-differs-from-y"] > 0
    for _ in range(180):
        S = rng.randrange(20, 150)
        w = (1,) + tuple(rng.randrange(2) for _ in range(S - 1))
        smallest_check(w, None)
        check_swaps(w)
        check_lift(w, rng.randrange(0, 36), rng.randrange(0, 61), False)
        count_windows(w)
    check_trials()
    for n in range(2, 8):
        for w in product((0, 1), repeat=n):
            for reverse in (False, True):
                cuts(w, reverse, True)
    for _ in range(120):
        w = tuple(rng.randrange(2) for _ in range(rng.randrange(35, 100)))
        for reverse in (False, True):
            cuts(w, reverse, False)
        shift_family(rng.randrange(50, 150), rng.randrange(5, 17), rng.randrange(5, 22))
    assert (
        min(
            tot[k]
            for k in (
                "negative-nonzero",
                "negative-zero",
                "nonnegative",
                "carry-present",
                "even-u",
                "single-one-witnesses",
            )
        )
        > 0
    )
    check_radius()
    assert tot["white-before-binary-radius"] > 0
    check_sparse()
    check_initial_states()
    print(dict(sorted(tot.items())))


if __name__ == "__main__":
    run()
