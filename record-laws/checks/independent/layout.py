"""Exact dyadic check of Sections 2, 6 and 10. Python 3.10+, no imports from the project.

Use an independent, deliberately excessive denominator at each depth.
No rounding is used, even for individual losing competitors.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd


def numerator_step(x):
    return (3*x+431)//2 if x & 1 else x//2


def component():
    # Follow to the first repeated value, without using the 61 and 59 cutoffs.
    hits = []
    tails = []
    periods = []
    for t in range(1, 394, 3):
        seen = {}
        x = t
        while x not in seen and x != 119:
            assert len(seen) < 1000
            seen[x] = len(seen)
            x = numerator_step(x)
        if x == 119:
            hits.append(t)
        else:
            tails.append(seen[x])
            periods.append(len(seen)-seen[x])
    assert hits == [238] and max(tails) <= 61 and max(periods) <= 59
    walk = [15]
    for _ in range(11):
        walk.append(numerator_step(walk[-1]))
    assert walk == [15, 238, 119, 394, 197, 511, 982, 491, 952, 476, 238, 119]
    print("119 reached from", hits, "other tails <=", max(tails), "periods <=", max(periods))
    print("Numerator orbit", walk)


def longest(j, before, after, b):
    # Code (2) (2,1,2,4)^q (2)^r directly, then follow its least start.
    q, r = divmod(j-1, 4)
    word = [2] + [2, 1, 2, 4]*q + [2]*r
    total = num = 0
    for a in word:
        num = 3*num + (1 << total)
        total += a
    assert total == (9*j-1)//4 and num%2
    mod = 2**(total+1)
    x = (2**total-num)*pow(3**j, -1, mod) % mod
    y = x
    for a in word:
        u = 3*y+1
        assert (u & -u) == 2**a
        y = u >> a
    assert 2**total*y == 3**j*x + num
    v = Fraction(after[y % len(after)], 1 << b)
    old = Fraction(before[y % len(before)], 1 << (b-j-2))
    assert v == Fraction(num, 2**total)
    margin = (v-old)*Fraction(2**total, 3**j)
    assert margin == (Fraction(1, 3) if j <= 4 else Fraction(5, 27))
    count = sum((t >> (b-total)) & 1 for t in after)
    assert count > 0 and (r != 0 or count == 1)
    return count


def heights():
    # At depth j use a common scale 2^b based on the sum of all exponent
    # cutoffs to date. At depth 13 this uses b = 117.
    h = [0]
    b = s = 0
    start = 15*pow(431, -1, 1 << 30) % (1 << 30)
    assert start == 961634209
    y = start
    for j, gap in enumerate([2] + [2, 1, 2, 4]*3, 1):
        m = len(h)
        out = [0]*(3*m)
        for a in range(1, j+3):
            inv = pow(2, -a, 3*m)
            for z, u in enumerate(h):
                r = (3*z+1)*inv % (3*m)
                v = ((1 << b) + 3*u) << (j+2-a)
                if v > out[r]:
                    out[r] = v
        x = 3*y+1
        assert x % (1 << (gap+1)) == 1 << gap
        y = x >> gap
        s += gap
        old = Fraction(h[y % m], 1 << b)
        nlong = longest(j, h, out, b+j+2)
        h = out
        b += j+2
        shift = (min(v & -v for v in h if v)).bit_length()-1
        assert b-shift == (9*j-1)//4
        assert max(h) == (3**j-2**j) << (b-j)
        current = Fraction(h[y % len(h)], 1 << b)
        gain = Fraction(3**j, 2**s)
        assert current == y - gain*start and current > old
        margin = (current-old)/gain
        assert margin >= Fraction(5, 27)
        if j >= 5:
            assert margin == Fraction(5, 27)
        print(f"Depth {j:2d}   cells {len(h):7d}   scale exponent {b:3d}   "
              f"minimum {b-shift:2d}   longest records {nlong:2d}   path S {s:2d}   advantage {margin}")
    assert (s, b, b-shift, y) == (29, 117, 29, 2855725)
    assert current == Fraction(148175693, 2**29)
    assert gcd(148175693, 2**29) == 1 and old <= Fraction(148175692, 2**29)
    print("Exact H13 and H12 at", y, current, old)
    return [v >> (b-29) for v in h]


def layout(h):
    M, R, D = 3**13, 3**12, 1 << 29
    mesh = [(128+i%128) << (i//128) for i in range(1153)]
    walls = [3*x+512 for x in mesh]
    hits = []
    for a in range(1, 11):
        e = [x << a for x in mesh]
        for i in range(1152):
            lo = max(0, bisect_right(e, walls[i])-1)
            hi = min(1152, bisect_left(e, walls[i+1]))
            size = max(0, hi-lo)
            hits.append(size)
            high = 128*(512 << a) < walls[i+1]
            assert high == (a == 1 and i >= 1066)
            if high:
                assert size == 0
    print("Intervals", Counter(hits))
    assert Counter(hits) == {0: 4821, 1: 2680, 2: 4019}
    thresholds = [w*D for w in walls[1:]]
    nums = [0]*10
    ties = [0]*10
    counts = []
    for r in range(1, R):
        if r%3 == 0:
            continue
        assert r-1-r//3 == len(counts)
        t = 3*r+1
        prior = -1
        for k in range(10):
            t = (t+M*(t%2))//2
            wallcut = h[t] << (k+10)
            if k%2 == 1:
                assert prior == wallcut
            assert prior <= wallcut
            prior = wallcut
            off = bisect_right(thresholds, wallcut)
            nums[k] += 1152-off
            ties[k] += (off > 0 and thresholds[off-1] == wallcut)
            if k == 0:
                counts.append(1152-off)
    assert len(counts) == 354294
    assert sum(counts) == 313677563 and sum(nums) == 1535665094
    assert sum(ties) == 1365432
    assert sum(counts)*22 % 8 == 2
    assert (sum(counts)*22+7)//8 == 862613299
    print("Retained terms", nums, sum(nums))
    print("Strict ties omitted", ties, sum(ties))
    print("Packed", sum(counts), "positions, omitted", 1152*len(counts)-sum(counts),
          "bytes", (sum(counts)*22+7)//8, "unused bits", (-22*sum(counts))%8)
    assert counts[-1] == 0 and counts.count(0) == 1
    print("Empty columns", counts.count(0), "last unit", R-1, "entries", counts[-1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to keep assertions enabled")
    component()
    layout(heights())
    print("PASS")
