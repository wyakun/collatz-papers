"""Certify displayed rounding with rational interval arithmetic after direct odd-start enumeration."""
from fractions import Fraction as F
from math import ceil, floor, comb
from pathlib import Path
from collections import defaultdict
import argparse
import re
import subprocess
import sys
if not __debug__:
    raise RuntimeError("assertions required")
Q = 10**24
S = 2**26


def loginterval(x):
    assert 1 <= x <= F(4, 3)
    t = (x-1)/(x+1)
    lo = F(0)
    power = t
    for j in range(1, 33, 2):
        lo += 2*power/j
        power *= t*t
    hi = lo+2*power/(33*(1-t*t))
    return floor(Q*lo), ceil(Q*hi)


def total(items):
    a = b = 0
    for x in items:
        u, v = loginterval(x)
        a += u
        b += v
    return (F(a, Q), F(b, Q))


def certify(interval, text, places):
    lo, hi = interval
    centre = F(text)
    eps = F(1, 2*10**places)
    assert centre-eps < lo <= hi < centre+eps, (lo, hi, text, places)
    return min(lo-centre+eps, centre+eps-hi)


root = next(p for p in Path(__file__).resolve().parents
            if (p/'checks'/'tables.py').is_file() and (p/'paper'/'main.tex').is_file())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("executable", type=Path, help="odd_starts executable")
args = parser.parse_args()
run = subprocess.run([str(args.executable.resolve())], capture_output=True, check=True)
records = run.stdout.decode('ascii')
enumerated = run.stderr.decode('ascii').splitlines()
assert len(enumerated) == 9
print('\n'.join(enumerated))
original = subprocess.check_output(
    [sys.executable, '-B', str(root/'checks'/'tables.py')]).decode('ascii')
assert original.splitlines()[-1] == 'PASS'
src = (root/'paper'/'main.tex').read_text(encoding='utf-8')
matches = re.findall(r'^\s*(\d+)&(\d+)&(\d+)&(\d+)&([\d.]+)&([\d.]+)&([\d.]+)\\\\$', src, re.M)
assert len(matches) == 9, matches
raw = [s.split() for s in original.splitlines() if re.match(r'^\s*[1-9]\s+', s)]
assert len(raw) == 9
by_n = defaultdict(dict)
heights = defaultdict(dict)
jumps = defaultdict(F)
for s in records.splitlines():
    n, r, x, y, t, z, old = map(int, s.split())
    assert r == y % 3**n and y % 2 and x % 2 and n <= t < 3*n
    assert x < 2**(t+1) and y < 2*3**n and y*S-z == x*3**n*2**(26-t)
    assert x not in by_n[n] and r not in heights[n]
    factor = F(y*S-old, y*S-z)
    assert 1 < factor <= 1+F(1, 3*x)
    by_n[n][x] = factor
    heights[n][r] = z
    jumps[n] += F(z-old, S*3**n)
seen = set()
bestrounding = F(1)
for n in range(1, 10):
    old = by_n[n-1]
    new = by_n[n]
    born = set(new)-set(old)
    assert born.isdisjoint(seen)
    seen.update(new)
    A = total(new.values())
    B = total(new[x] for x in born)
    L = total(old[x]/new.get(x, 1) for x in old)
    J = (jumps[n], jumps[n])
    counts = [n, len(new), len(born), len(seen)]
    # The number of n-part positive compositions of duration < 3n is
    # sum(C(t-1,n-1), t=n,...,3n-1) = C(3n-1,n).
    expected = f"Depth {n}: {comb(3*n-1,n)} least starts, {len(new)} records"
    assert enumerated[n-1] == expected
    assert counts == list(map(int, matches[n-1][:4]))
    assert counts == [int(raw[n-1][j]) for j in (0, 2, 3, 4)]
    for interval, text in zip((A, B, L), matches[n-1][4:]):
        bestrounding = min(bestrounding, certify(interval, text, 6))
    for interval, text in zip((A, B, L, J), raw[n-1][5:]):
        certify(interval, text, 9)
    # All inequalities above are rational. Floats here are for display only.
    print(*counts, *(f"{float(z[0]):.12f}" for z in (A, B, L, J)))
print("Minimum distance from a six-place rounding midpoint exceeds", floor(bestrounding*10**14)/10**14)
print("All six-place manuscript entries and nine-place script entries rigorously enclosed.")
print("PASS")
