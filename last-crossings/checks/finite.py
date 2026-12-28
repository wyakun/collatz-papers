"""Exact finite tests for Last Crossings. Run with python -B checks/finite.py.
The tests use only the standard library. They do not test asymptotic claims.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random


if not __debug__:
    raise SystemExit("Assertions must be enabled")


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def determinant(rows):
    """Bareiss elimination, including exact divisibility and row swaps."""
    a = list(map(list, rows))
    prev = sign = 1
    n = len(a)
    for j in range(n-1):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign *= -1
        diag = a[j][j]
        for k in range(j+1, n):
            for t in range(j+1, n):
                top = diag*a[k][t] - a[k][j]*a[j][t]
                a[k][t], rem = divmod(top, prev)
                assert not rem
            a[k][j] = 0
        prev = diag
    return sign*a[-1][-1]


def vp(n, p):
    assert n != 0
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def partition_checks():
    """Use exact reciprocal times for synthetic and integer-bit height data.
    The strip lemma assumes only h_i >= 1 and consecutive changes at most one.
    """
    paths = []
    for start in (1, 7, 27, 37, 511, 8191, 3**16-1, 2**23-1):
        x = [start]
        for _ in range(500):
            x.append(step(x[-1]))
        paths.append([a.bit_length() for a in x])
    for moves in product((-1, 0, 1), repeat=7):
        h = [2]
        for delta in moves:
            h.append(max(h[-1]+delta, 1))
        paths.append(h)
    cases = full = 0
    for h in paths:
        n = len(h)-1
        assert min(h) >= 1 and all(abs(a-b) <= 1 for a, b in zip(h, h[1:]))
        t = [Q(0)]
        for a in h[:-1]:
            t.append(t[-1]+Q(1, a))
        for length in (Q(1, 2), Q(5, 2), Q(3), Q(11, 3), Q(7)):
            cuts = {0, n}
            b = 0
            while t[n]-t[b] >= length:
                j = b + 1
                while t[j]-t[b] < length:
                    j += 1
                c = min(range(b, j), key=h.__getitem__)
                assert length <= t[j]-t[b] <= length+1
                assert h[c]*length <= j-b
                cuts.add(c)
                full += 1
                b = j
            cuts = sorted(cuts)
            assert sum(h[c] for c in cuts[1:-1])*length <= n
            assert all(t[j]-t[i] <= 2*(length+1) for i,j in zip(cuts, cuts[1:]))
            cases += 1
    print("Deterministic strip subdivisions", cases, "full strips", full)


def start_for_parities(bits):
    residue = odd = constant = 0
    for i, bit in enumerate(bits):
        a = 3**odd
        assert (a*residue+constant) % 2**i == 0
        if ((a*residue+constant) >> i) % 2 != bit:
            residue += 2**i
        if bit:
            constant = 3*constant + 2**i
            odd += 1
    return residue + 2**len(bits)


def crossing_checks():
    for N in range(1, 11):
        starts = set()
        intercepts = set()
        for bits in product((0, 1), repeat=N):
            x = start_for_parities(bits)
            starts.add(x)
            v, u, c = x, 0, 0
            for i, bit in enumerate(bits):
                assert v % 2 == bit
                c = (3 if bit else 1)*c+bit*2**i
                u += bit
                v = step(v)
                assert 2**(i+1)*v == 3**u*x+c
            intercepts.add(Q(c, 3**u))
        assert starts == set(range(2**N, 2**(N+1)))
        assert len(intercepts) == 2**N
    print('Parity bijections and intercept injections', 2**(N+1)-2, 'words')


def record_weight_checks():
    """2^b_i encodes b_i = 1+m_(i+1)-m_i on strict suffix minima."""
    windows = pairs = repeats = enlarged = extra = near_pairs = 0
    for n in range(1, 14):
        for x in list(range(1, 351)) + [2**n-1, 3**n-1]:
            y = [x]
            for _ in range(n):
                y.append(step(y[-1]))
            h = [k+1 for k in y]
            suffix = [min(h[i:]) for i in range(n+1)]
            pos = [i for i in range(n) if suffix[i] < suffix[i+1]]
            assert pos == [i for i in range(n) if h[i] < min(h[i+1:])]
            assert all(y[i] % 2 == 1 for i in pos)
            assert len({y[i] for i in pos}) == len(pos)
            if len(set(y)) < n+1:
                repeats += 1
            weights = [Q(2*suffix[i+1], suffix[i]) for i in pos]
            assert all(2 < b <= 3 for b in weights)
            assert prod(weights) == Q(2**len(pos)*h[-1], min(h))
            for a, j in enumerate(pos):
                w = Q(1)
                for i in range(a, len(pos)):
                    l = pos[i]
                    w *= weights[i]
                    assert w <= Q(3*2**(l-j)*h[l], h[j])
                    pairs += 1
            # Include one date per additional state with
            # H_i - m_i <= H_i/8, tested without logarithmic rounding.
            chosen, used = set(pos), {h[i] for i in pos}
            for i in range(n):
                if h[i] not in used and h[i]**7 <= suffix[i]**8:
                    chosen.add(i)
                    used.add(h[i])
            chosen = sorted(chosen)
            assert len(chosen) == len(used)
            if len(chosen) > len(pos):
                enlarged += 1
                extra += len(chosen)-len(pos)
                assert h[chosen[0]]**7 <= min(h)**8
                masses = [Q(2*suffix[i+1], suffix[i]) for i in chosen]
                assert prod(masses) == Q(2**len(chosen)*h[-1], min(h))
                for a, j in enumerate(chosen):
                    w = Q(1)
                    for u in range(a, len(chosen)):
                        l = chosen[u]
                        w *= masses[u]
                        assert w <= Q(3*2**(l-j)*suffix[l], suffix[j])
                        near_pairs += 1
            windows += 1
    assert pairs and repeats and enlarged and near_pairs
    print('Enlarged sampling sets', enlarged, 'extra dates', extra, 'intervals', near_pairs)
    print('Suffix-minimum weights', windows, 'windows,', repeats, 'with repeats,',
          pairs, 'intervals')


def noisy_crossing_checks():
    """Exact rounding and bracketing for signed errors of one bit."""
    count = bands = even = 0
    for n in range(4, 10):
        for x in [2**n-1, 2**(n-1)-1, 3*2**n-1, 27, 31, 63, 103, 127, 137, 255]:
            y = [x]
            for _ in range(n):
                y.append(step(y[-1]))
            for m in range(2, max(y).bit_length()+1):
                if min(y)+1 >= 2**(m-1) or y[-1]+1 <= 2**(m+1):
                    continue
                lo, hi = [max(i for i, v in enumerate(y) if v+1 <= 2**t)
                          for t in (m-1, m+1)]
                choices = set()
                for errors in product((-1, 1), repeat=n+1):
                    j = max(i for i, v in enumerate(y)
                            if v+1 <= 2**(m-errors[i]))
                    assert lo <= j <= hi < n and y[j]+1 <= 2**(m+1)
                    even += int(y[j] % 2 == 0)
                    choices.add(j)
                    count += 1
                assert min(choices) == lo and max(choices) == hi
                bands += 1
    assert bands and even
    print('Noisy dates', count, 'sign patterns over', bands, 'bands,', even, 'even inputs')


def sharpness_checks():
    for J in range(1, 129):
        x = 2**J-1
        for i in range(J):
            assert x+1 == 2**(J-i)*3**i
            assert vp(x+1, 2)+i-J == 0 and vp(x+1, 3) == i
            x = step(x)
        assert x == 3**J-1
        x = 3**J-1
        for i in range(J):
            assert (x+1)*2**i >= 3**J
            x = step(x)
    print('All-odd and shifted-power endpoints', 128)


def pivot_checks():
    """Translate multivariate supports and check the actual pivot minors."""
    assert determinant([[1, 1], [1, 1]]) == 0
    rng = Random(308)
    ties = 0
    for _ in range(1000):
        support = {a: rng.choice((-2, -1, 1, 2))
                   for a in product(range(3), repeat=3) if rng.randrange(3) == 0}
        if not support:
            support[(1, 0, 1)] = 1
        shifts = list(product(range(2), repeat=3))
        w = [rng.randint(-2, 2) for _ in range(3)]
        def key(a):
            return sum(x*y for x, y in zip(a, w)), a
        lead = min(support, key=key)
        ties += int(sum(key(x)[0] == key(lead)[0] for x in support) > 1)
        shifts.sort(key=key)
        pivots = [tuple(x + y for x, y in zip(lead, b)) for b in shifts]
        mat = [[support.get(tuple(x - y for x, y in zip(a, b)), 0)
                for a in pivots] for b in shifts]
        assert all(mat[i][j] == 0 for i in range(len(mat)) for j in range(i))
        assert determinant(mat) == support[lead]**len(mat)
    print('Translate minors', 1000, 'including ties', ties)


def affine(bits):
    x, s = Q(1), Q(0)
    for b in bits:
        if b:
            s += x / 3
            x *= Q(2, 3)
        else:
            x *= 2
    return x, s


def periodic_checks():
    """Fixed point and residue locking in Theorem 6.4, including negative roots."""
    count = 0
    for l in range(3, 10):
        for word in product((0, 1), repeat=l):
            if not 2**l < 3**sum(word) or sum(word) == l:
                continue
            x, s = affine(word)
            r = s / (x-1)
            assert r.denominator % 2
            assert x*r-s == r
            j = 6
            pre = word*j
            n = start_for_parities(pre)
            assert (n*r.denominator - r.numerator) % 2**(j*l) == 0
            # Force a different block after the repetitions. The precision
            # of equality with the fixed point ends at the first changed bit.
            for t in range(l):
                if word[t] == word[(t+1) % l]:
                    continue
                changed = list(word)
                changed[t], changed[(t+1) % l] = changed[(t+1) % l], changed[t]
                bits = pre + tuple(changed) + word*2
                start = start_for_parities(bits)
                diff = next(i for i, (a,b) in enumerate(zip(changed, word)) if a != b)
                assert vp(start*r.denominator-r.numerator, 2) == j*l + diff
                count += 1
            # One parameter describes every state of an attached periodic tail.
            bits = tuple(reversed(word)) + pre
            start = y = start_for_parities(bits)
            X, S = Q(1), Q(0)
            for i, b in enumerate(bits):
                assert y % 2 == b and X*y == start + S
                if i == l:
                    par, phase = X*(y-r), r
                if i >= l:
                    assert y == par/X + phase
                    phase = (3*phase+1)/2 if b else phase/2
                if b:
                    assert X/3*(3*y+1) == start + (S+X/3)
                    S += X/3
                    X *= Q(2,3)
                else:
                    X *= 2
                y = step(y)
            assert phase == r
    print('Periodic block changes with exact first differing bit', count)


def clock_checks():
    """Exhaust the finite tradeoff with positive slack and 0 < g < 1."""
    count = 0
    for N in range(1, 10):
        for Qn in range(1, N+1):
            for R in range(Qn+1):
                for r, rest, even in product(range(R+1), range(Qn-R+1), range(N-Qn+1)):
                    a = r + rest
                    b = a + even
                    for g in (Q(1, 4), Q(7, 12), Q(9, 10)):
                        slack = max(0, b + g*r - g*R)
                        assert b + g*a <= g*Qn + slack
                        assert (1+g)*(b+a) <= 2*(g*Qn + slack)
                        assert max(Q(N-b, N), Q(Qn-a, Qn)) >= (N-slack)/(N+g*Qn)
                        count += 1
    print('Clock tradeoffs', count)


if __name__ == '__main__':
    pivot_checks()
    crossing_checks()
    sharpness_checks()
    periodic_checks()
    partition_checks()
    record_weight_checks()
    noisy_crossing_checks()
    clock_checks()
