"""Two exact finite constructions. Python 3.10+, standard library, assertions on.

The forward search uses no previous table, and tests every composition that
keeps its intercept at least 1/4 at every odd return. It recovers the least
representatives by modular inversion. The backward recursion stores only
intercepts. The checks use exact fractions and compare logarithms by
comparing products. Floating point is used only to print rounded columns.
"""
from fractions import Fraction as Q
from math import prod, log
import argparse


def bellman(previous):
    m = len(previous)
    table = []
    depth = 1
    while 3**depth <= m:
        depth += 1
    for y in range(3*m):
        best = Q(0)
        for a in range(1, depth+3):
            z, rem = divmod((y << a)-1, 3)
            if rem == 0:
                best = max(best, (1+3*previous[z % m])/(1 << a))
        table.append(best)
    return table


def candidates(n, j=0, t=0, c=0, word=()):
    # h = c/2^t. An admissible next step must leave h' >= 1/4.
    if j == n:
        yield word, t, c
        return
    d = 3*c + (1 << t)
    a = 1
    while (1 << (t+a)) <= 4*d:
        yield from candidates(n, j+1, t+a, d, word+(a,))
        a += 1


def forward(n):
    top = {}
    count = 0
    m = 3**n
    for word, t, c in candidates(n):
        count += 1
        assert n <= t < 3*n
        r = c*pow(2, -t, m) % m
        h = Q(c, 1 << t)
        if r in top:
            assert h != top[r][0]
            if h < top[r][0]:
                continue
        top[r] = h, word, t
    return top, count


def realize(n, word):
    m = 3**n
    # Recover x by the odd output bit, then read the true gaps.
    t = sum(word)
    c = sum(3**(n-j-1) << sum(word[:j]) for j in range(n))
    x = (((1 << t)-c)*pow(m, -1, 2 << t)) % (2 << t)
    y = x
    for a in word:
        assert y % 2
        y = 3*y+1
        assert y % (2 << a) == (1 << a)
        y >>= a
    assert y % 2 and y < 2*m and x*m+c == (y << t)
    return x, y


def product_log(factors):
    # Display only. The individual factors are close to one.
    return sum(log(float(t)) for t in factors)


def check(last):
    prev = [Q(0)]
    past, scores, old = set(), {}, {}
    total = Q(1)
    print(" n   live  labels  new  seen   A_n          B_n          loss_from_prev   J_n")
    for n in range(1, last+1):
        m = 3**n
        H = bellman(prev)
        top, count = forward(n)
        new = {}
        words = {}
        raw = Q(0)
        for r in range(m):
            h0 = prev[r % len(prev)]
            h1 = top[r][0] if r in top else Q(0)
            assert max(h0, h1) == H[r]
            if h1 <= h0:
                continue
            _, word, t = top[r]
            x, y = realize(n, word)
            assert y % m == r and x not in new
            gap = (h1-h0)*(1 << t)/m
            assert 0 < gap <= Q(1,3)
            factor = (y-h0)/(y-h1)
            assert factor == 1+gap/x
            new[x] = factor
            words[word] = x, t, gap
            raw += h1-h0
        assert raw/m == sum(gap/(1 << t) for x, t, gap in words.values())
        # At the same endpoint the gap words (1,4) and (2,2) compete.
        if n == 1:
            assert words[(1,)][0] == 3 and H[5 % m] == Q(1, 2)
        if n == 2:
            assert realize(n, (1, 4)) == (3, 1)
            assert realize(n, (2, 2)) == (1, 1)
            assert Q(1) - 3 * Q(3**n, 2**5) == Q(5, 32) < prev[1]
            assert H[1] == Q(7, 16) and words[(2, 2)][0] == 1
            assert 3 in scores and 3 not in new
        fresh = set(new)-set(scores)
        assert fresh.isdisjoint(past)
        past.update(new)
        for word, (x, t, gap) in words.items():
            a = word[-1]
            if n > 1:
                z, t0, g0 = old[word[:-1]]
                assert gap <= g0 and t == t0+a and (x-z) % (2 << t0) == 0
                assert (x == z) == (x not in fresh)
            mate = word[:-1] + (a+1 if a % 2 else a-1,)
            assert words[mate][2] == gap
            if a >= 3:
                assert words[word[:-1]+(a-2,)][2] >= gap
        births = [new[x] for x in fresh]
        losses = [f/new.get(x, Q(1)) for x, f in scores.items()]
        assert all(f >= 1 for f in losses)
        current = prod(new.values(), start=Q(1))
        assert current*prod(losses) == total*prod(births)
        for s in (1, 2, 3):
            beta = Q(1, 2**s)
            Z = sum(beta**t for x, t, g in words.values())
            B = sum(Q(1,x**s) for x in fresh)
            # Geometric gaps at q = 1-2^-s, realized by the actual words.
            assert sum((1-beta)**n * beta**(t-n) for x,t,g in words.values()) == (2**s-1)**n * Z
            if n > 1:
                assert B <= (1+1/(1-beta))*Z
                for c in (Q(0), Q(1,12), Q(1,3)):
                    zc = sum(beta**t for x,t,g in words.values() if g >= c)
                    fresh_zc = sum(beta**t for x,t,g in words.values() if g >= c and x in fresh)
                    assert beta*zc <= (1+beta)*fresh_zc
                    assert (c/2)**s*beta/(1+beta)*zc <= B
        print(f"{n:2} {count:6} {len(new):7} {len(fresh):4} {len(past):5} "
              f"{product_log(new.values()):.9f}  {product_log(births):.9f}  "
              f"{product_log(losses):.9f}   {float(raw/m):.9f}")
        prev, scores, old, total = H, new, words, current
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--last", type=int, default=9)
    args = arg.parse_args()
    if args.last < 1:
        arg.error("--last must be positive")
    check(args.last)
