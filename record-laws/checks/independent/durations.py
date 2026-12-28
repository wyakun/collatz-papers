"""Independent finite checks for exact durations, with no project imports.

Usage: python -B durations.py [output_of_packed_orbit]
The optional file may use UTF-8 or PowerShell's UTF-16.
"""
from array import array
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys


def step(b):
    return b // 2 if b % 2 == 0 else b + (b + 431) // 2


def find_cycle(start):
    # Floyd's algorithm, then the exact tail and the primitive cycle.
    u, v = step(start), step(step(start))
    while u != v:
        u, v = step(u), step(step(v))
    u = start
    tail = []
    while u != v:
        tail.append(u)
        u, v = step(u), step(v)
    cycle = [u]
    u = step(u)
    while u != v:
        cycle.append(u)
        u = step(u)
    assert len(set(tail+cycle)) == len(tail)+len(cycle)
    return tail, cycle


def basin():
    hits = []
    tails, periods = {}, {}
    for b in range(1, 394, 3):
        tail, cycle = find_cycle(b)
        if 119 in tail or 119 in cycle:
            hits.append(b)
            continue
        tails[b], periods[b] = len(tail), len(cycle)
        # Test the paper's loop independently of cycle extraction.
        x = b
        for _ in range(61):
            assert x != 119
            x = step(x)
        z = x
        for _ in range(59):
            assert x != 119
            x = step(x)
            if x == z:
                break
        assert x == z
    assert hits == [238] and len(tails) == 130
    assert max(tails.values()) == 61 and max(periods.values()) == 59
    print("131 inputs, hits", hits, "max tail 61 at", [b for b in tails if tails[b] == 61])
    print("Period histogram", Counter(periods.values()))
    before, cycle = find_cycle(15)
    assert before == [15]
    assert cycle == [238, 119, 394, 197, 511, 982, 491, 952, 476]
    print("Transient", before, "primitive cycle", cycle)
    x = 15
    for _ in range(4):
        for a, z in zip([2, 1, 2, 4], [197, 511, 491, 119]):
            if x == 15:
                assert (3*x+431) == 4*119
                x = 119
            assert z % 2 and (z << a) == 3*x+431
            x = z
    # Verify the four terminal fractions without assuming the orbit formula.
    w = F(15)
    for r, (m, i, t) in enumerate([(119,0,0), (197,0,7), (511,1,5), (2395,3,3)]):
        w = (3*w+431)/4
        assert w == F(m, 2**i) and (2+2*r+t)%9 == 2
        x = m
        for _ in range(i+t):
            x = step(x)
        assert x == 119
    assert 119*F(4,3) == 15+F(431,3)
    assert 15*F(512,81) == 15+431*F(5,27)


def label(word, residue):
    n, S = len(word), sum(word)
    # Lift the least positive odd member of the endpoint residue back
    # through the entire word. Each inverse step is integral and odd.
    y = residue + (1-residue%2)*3**n
    x = y
    for a in word[::-1]:
        x, rem = divmod((x << a)-1, 3)
        assert x > 0 and x%2 and rem == 0
    assert x < 2**(S+1)
    z = x
    for a in word:
        z, rem = divmod(3*z+1, 2**a)
        assert rem == 0 and z % 2
    assert z == y
    return x, y, (y << S) - 3**n*x


def records():
    # Forward expansion of strict record prefixes only. A path tied or
    # beaten by a shorter path remains so under any common extension.
    # At a unit endpoint, a last gap 1 or 2 always gives h >= 1/4.
    # Therefore a candidate below 1/4 can be discarded at every depth.
    # No duration cutoff, inverse lookup or table printed by a checker.
    scale = 1 << 48
    height = array("Q", [0])
    tag = array("Q", [0])
    catalogue = set()
    for n in range(1,14):
        N = 3*len(height)
        gain_den = 3**n
        best = height*3
        next_tag = array("Q", [0])*N
        for r, code in enumerate(tag):
            if not code and n > 1:
                continue
            t = 3*r+1
            u = scale+3*height[r]
            a = 0
            while u >= scale//2:
                a += 1
                assert a < 16 and u%2 == 0
                u //= 2
                t = (t+N*(t%2))//2
                if u > best[t]:
                    best[t] = u
                    next_tag[t] = code*16+a
                elif u == best[t]:
                    assert not next_tag[t] or next_tag[t] == code*16+a
        nrec = 0
        longest = 0
        prize = []
        for k, code in enumerate(next_tag):
            if not code:
                continue
            nrec += 1
            s = 48 - ((best[k] & -best[k]).bit_length()-1)
            if s > longest:
                longest, prize = s, []
            if s == longest:
                prize.append(k)
        q, r = divmod(n-1,4)
        assert longest == (9*n-1)//4 == 9*q+2+2*r
        assert r != 0 or len(prize) == 1
        central = (2,) + (2,1,2,4)*q + (2,)*r
        got = False
        for k in prize:
            word = tuple(int(a, 16) for a in format(next_tag[k], "x"))
            assert len(word) == n and sum(word) == longest
            x, y, num = label(word, k)
            assert num%2 and (num << (48-longest)) == best[k]
            gap = F((best[k]-height[k%len(height)]) << longest, scale*gain_den)
            assert 0 < gap <= F(1,3) and all(a < 10 for a in word)
            assert len(set(word)) <= 10
            if word == central:
                got = True
                assert gap == (F(1,3) if n <= 4 else F(5,27))
                m, i = [(119,0), (197,0), (511,1), (2395,3)][r]
                assert (431*num+15*gain_den) << i == m << longest
                assert (431*(y << i)-m) % gain_den == 0
                if n == 13:
                    assert (x,y,num) == (961634209,2855725,148175693)
            fields = (n, "".join(map(str, word)), k, num, str(gap))
            catalogue.add(fields)
            print("WORD", *fields)
        assert got
        print("Depth", n, "records", nrec, "max", longest, "multiplicity", len(prize))
        height, tag = best, next_tag
    assert len(catalogue) == 94
    print("Total longest words", len(catalogue))
    return catalogue


def compare(got, file):
    raw = Path(file).read_bytes()
    data = raw.decode("utf-16" if raw[:2] in (b"\xff\xfe",b"\xfe\xff") else "utf-8-sig")
    others = []
    for line in data.splitlines():
        if line.startswith("WORD "):
            _, n, word, k, num, gap = line.split()
            others.append((int(n), word, int(k), int(num), gap))
    assert len(others) == len(got) and set(others) == got
    print("Matched every word, residue, intercept and advantage in", file)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    basin()
    got = records()
    for path in sys.argv[1:]:
        compare(got, path)
    print("PASS")
