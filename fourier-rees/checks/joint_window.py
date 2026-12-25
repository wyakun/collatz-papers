"""Small exact checks for the joint window and the prescribed flanks.

Compare shortcut iteration against word formulae and translated counting,
including arbitrary prescribed ends. No asymptotic estimate is tested.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, comb

if not __debug__:
    raise RuntimeError("Enable assertions. Run Python without -O or PYTHONOPTIMIZE.")


def step(x):
    return (3*x + 1) // 2 if x % 2 else x // 2


def read(x, length):
    w = []
    for _ in range(length):
        w.append(x % 2)
        x = step(x)
    return tuple(w), x


def rep(w):
    # 2^len(w) out = 3^sum(w) in + B
    B = 0
    for i, bit in enumerate(w):
        if bit:
            B = 3*B + 2**i
    M, N = 3**sum(w), 2**len(w)
    n = (-B * pow(M, -1, N)) % N
    u = (M*n + B) // N
    assert (M*n+B) == u*N and 0 <= u < M
    return n, u


def core_checks():
    tested = 0
    for S in range(1, 12):
        N = 2**S
        observed = {w: (x, u) for x in range(1, N, 2) for w, u in [read(x, S)]}
        for tail in product((0, 1), repeat=S-1):
            w = (1,) + tail
            n, u = rep(w)
            assert observed[w] == (n, u)
            M = 3**sum(w)
            d = 1 - u % 2
            x, y = n + d*N, u + d*M
            assert read(x, S) == (w, y) and y % 2 == 1
            assert read(n+(1-d)*N, S)[1] % 2 == 0
            for H, P in [(1, 2), (3, 4), (9, 8), (27, 16)]:
                for j in (0, 1):
                    for b in range(1, P, 2):
                        for a in {x % H, (x+1) % H}:
                            assert (d == j and x % H == a and y % P == b) == (
                                (n+N*j) % H == a and (u+M*j) % P == b)
                            tested += 1
            for m in range(6):
                a = (1,) + read(step(y), m)[0]
                assert rep(a)[0] == y % 2**(m+1)
    return tested


def translated_checks(fixed_first, H=9, P=8):
    # Compare all nonempty cells and all zero counts by exact Counter equality.
    # The predicted counter is built in the coordinates after the prefix,
    # with the suffix and endpoint imposed by one precomputed residue table.
    ntests = total = 0
    for D, S, t in product(range(4), range(1, 7), range(4)):
        C, N, B = 2**D, 2**S, 2**t
        period = 2*C*N*B
        suffix = [read(u, t) for u in range(P*B)]
        assert len({(w, y % P) for w, y in suffix}) == B*P
        cores = [(sum(w), *rep(w)) for w in product((0, 1), repeat=S)
                 if w[0] or not fixed_first]
        for X, L in [(0, period), (13, N+1), (3*period+1, N//2),
                     (period-3, period+7), (10**12+17, 2*period+3),
                     (Fraction(1, 2), Fraction(1, 2)),
                     (Fraction(3*N-1, 3), Fraction(N+2, 5)),
                     (Fraction(10**12+1, 7), Fraction(5*period+1, 7))]:
            direct, back = Counter(), Counter()
            for x in range(ceil(X), ceil(X+L)):
                A, z = read(x, D)
                if fixed_first and z % 2 == 0:
                    continue
                w, u = read(z, S)
                R, y = read(u, t)
                direct[A, sum(w), R, x % H, y % P] += 1
            for A in product((0, 1), repeat=D):
                n0, u0 = rep(A)
                M0 = 3**sum(A)
                low, high = (C*u0 + M0*(X-n0), C*u0 + M0*(X+L-n0))
                for s, n, u in cores:
                    for k in range((low-C*n)//(N*C), (high-C*n)//(N*C)+1):
                        z = n + N*k
                        if not low <= C*z < high or (z-u0) % M0:
                            continue
                        a = (n0 + C*((z-u0)//M0)) % H
                        R, y = suffix[(u+3**s*k) % (B*P)]
                        back[A, s, R, a, y % P] += 1
            assert back == direct, (X, L, D, S, t)
            if X == 0 and P % 2 == 0:
                # Over the entire doubled period, requiring an odd final
                # output picks one lift per choice of both ends and core.
                count = defaultdict(int)
                for (A, s, R, a, b), num in direct.items():
                    if b % 2:
                        count[A, s, R] += num
                j = int(fixed_first)
                assert len(count) == C*(S+1-j)*B
                assert all(val == comb(S-j, s-j) for (_, s, _), val in count.items())
            ntests += 1
            total += sum(direct.values())
    return ntests, total


def predecessor_checks():
    # Count the entire joint distribution after splitting each class in three.
    # Check the affine map in both directions, including a zero start.
    cases = inputs = 0
    for S, H, P in product(range(1, 10), (1, 3, 9), (1, 2, 8)):
        N = 2**S
        for X, L in [(0, 3*N), (Fraction(1, 3), Fraction(3*N+1, 2)),
                     (Fraction(10**12+17, 4), Fraction(N+5, 7)),
                     (N, Fraction(1, 4)), (Fraction(1, 4), Fraction(3, 4))]:
            direct, back = Counter(), Counter()
            for x in range(ceil(X), ceil(X+L)):
                word, out = read(x, S)
                s = sum(word)
                direct[x % H, s, out % P] += 1
                fine = x % (3*H)
                j = next(k for k in (1, 2, 3) if (fine+k*N) % 3 == 2)
                z = (2*(x+j*N)-1)//3
                assert step(z) == x+j*N
                assert read(z, S+1) == ((1,)+word, out+j*3**s)
            for fine in range(3*H):
                j = next(k for k in (1, 2, 3) if (fine+k*N) % 3 == 2)
                r = (2*(fine+j*N)-1)//3
                lo, hi = Fraction(2*(X+j*N)-1, 3), Fraction(2*(X+L+j*N)-1, 3)
                assert lo >= 0 and hi-lo == Fraction(2*L, 3)
                start = ceil(lo) + (r-ceil(lo)) % (2*H)
                for z in range(start, ceil(hi), 2*H):
                    x = step(z) - j*N
                    assert z % 2 and X <= x < X+L and x % (3*H) == fine
                    word, out = read(z, S+1)
                    s = sum(word)-1
                    back[fine % H, s, (out-j*3**s) % P] += 1
            assert direct == back
            cases += 1
            inputs += sum(direct.values())
    return cases, inputs


if __name__ == "__main__":
    print("lift equivalences:", core_checks())
    print("fixed first bit, tests and counted inputs:", *translated_checks(True))
    print("free first bit, tests and counted inputs:", *translated_checks(False))
    print("trivial moduli, tests and counted inputs:", *translated_checks(False, 1, 1))
    print("predecessor classes, tests and counted inputs:", *predecessor_checks())
