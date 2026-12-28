"""Independent exact check of Proposition 6.1 via integrated slope jumps.

Reads only the manuscript and, if supplied, a log of its standalone checker.
Only the Python standard library is required. Pass scalar.py output as an
optional positional argument to compare every value.
"""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
if len(sys.argv) > 2:
    raise SystemExit("Usage: python -B slopes.py [scalar.txt]")
root = Path(__file__).resolve().parents[2]
text = (root / "paper/main.tex").read_text(encoding="utf8")
start = text.index(r"\label{prop:scalar}")
stop = text.index(r"\end{proof}", start)
section = text[start:stop]
assert r"F(s,h)>\frac{20001}{20000}F(r,h)" in section
assert r"483 \psi(t)\le250\big(\psi((3t+8)/2)+\psi(t/2)\big)." in section
raw = section.split(r"\begin{array}{c|rrrrrrr}")[1].split(r"\end{array}")[0]
rows = [t.strip() for t in raw.replace(r"\midrule", "").split("\\\\")]
assert len(rows) == 4
data = []
for i, row in enumerate(rows):
    lab, *numbers = row.split("&")
    assert lab.strip() == ("t", r"\psi(t)")[i % 2]
    assert len(numbers) == 7 and all(s.isascii() and s.isdigit() for s in numbers)
    data.append(list(map(int, numbers)))
xx, yy = data[0] + data[2], data[1] + data[3]
assert xx == [2, 3, 4, 6, 8, 12, 16, 24, 48, 96, 192, 384, 768, 8192]
assert yy == [0, 85, 93, 150, 159, 202, 215, 249, 295, 340, 381, 412, 418, 0]

# For the entire real line, represent psi as sum of slope jumps times
# positive parts. Integrate all three transformed functions simultaneously.
slopes = [Q(0)] + [Q(yy[i + 1] - yy[i], xx[i + 1] - xx[i]) for i in range(13)] + [Q(0)]
event = defaultdict(lambda: [Q(0)] * 3)
for i, b in enumerate(xx):
    jump = slopes[i + 1] - slopes[i]
    for k, (v, w) in enumerate(((Q(1), 0), (Q(1, 2), 0), (Q(3, 2), 4))):
        event[(b - w) / v][k] += v * jump
m, f = [Q(0)] * 3, [Q(0)] * 3
gaps, ratios, rows = [], [], []
last = min(event)
for x in sorted(event):
    for k in range(3):
        f[k] += m[k] * (x - last)
        m[k] += event[x][k]
    last = x
    if not 2 <= x <= 8192:
        continue
    y, z, w = f
    g = 250 * z + 250 * w - 483 * y
    assert all(0 <= a <= 418 for a in f)
    gaps.append((g, x))
    if y:
        ratios.append(((z + w) / y, x))
    rows.append((x, y, z, w, g))
    print("EVENT", *rows[-1])
assert not any(m) and not any(f)
assert len(gaps) == 25 and min(gaps) == (Q(157, 8), 384)
assert sorted(gaps)[1][0] > Q(157, 8)
assert sorted(ratios)[1][0] > min(ratios)[0]
print("Minimum difference and runner-up", sorted(gaps)[:2])
print("Minimum ratio and runner-up", sorted(ratios)[:2])
if len(sys.argv) > 1:
    b = Path(sys.argv[1]).read_bytes()
    saved = b.decode("utf-16" if b.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig")
    records = [
        tuple(map(Q, line.split())) for line in saved.splitlines() if line and line[0].isdigit()
    ]
    assert records == rows
    print("All", len(rows), "rows and", len(rows) * 5, "values matched the interpolation log")

M = 3 ** 13
group = (Q(1, 4), Q(1, 2), Q(5, 4), Q(7, 8))
res = []
for d in group:
    n, b = d.numerator, d.denominator
    (r,) = [(n + t * M) // b for t in range(b) if (n + t * M) % b == 0]
    assert 0 <= r < M and r % 3 and b * r % M == n
    res.append(r)
    for j in range(1, 14):
        legal = []
        for a in range(1, j + 3):
            if ((r << a) - 1) % 3:
                continue
            legal.append(a)
            p = (2 ** a * d - 1) / 3
            assert p >= 0
            if p.denominator > 1:
                assert a == 1 and (d, p) in ((Q(5, 4), Q(1, 2)), (Q(7, 8), Q(1, 4)))
            z = ((r << a) - 1) // 3
            assert (z * p.denominator - p.numerator) % (3 ** (j - 1)) == 0
        assert legal == list(range((2, 1, 1, 1)[len(res) - 1], j + 3, 2))
    print("Dyadic", d, "residue", r, "first gap", legal[0])
assert len(set(res)) == 4
for a, b, k in ((0, 3, 1), (1, 2, 1), (1, 0, 0)):
    assert (3 * group[a] + 1 if k else group[a]) == 2 * group[b]
    assert ((3 * res[a] + 1 if k else res[a]) - 2 * res[b]) % M == 0
# Height equality is also attained. The first two dyadic values arise
# in one step and the last two by one additional exponent-one step.
assert group[0] == Q(1, 4) and group[1] == Q(1, 2)
assert max(0, yy[0]) == 0 and yy[-1] == 0 and yy[1] == 85

# Compare the manuscript's displayed integer powers without logarithms.
c = Q(20001, 20000)
raw = (483 * 630929752 * 20000) ** 84 * 2 ** 41
threshold = (250 * 10 ** 9 * 20001) ** 84 * 3 ** 41
assert raw > threshold and (584962499 ** 84) * 3 ** 41 > 10 ** (9 * 84)
print("Power comparison excess times 10^15 (floor)", (raw - threshold) * 10 ** 15 // threshold)

# A separate check from the entropy formula. Log bounds use rational
# summation with an explicit geometric remainder. Since pi>1/2, entropy
# decreases strictly on the relevant interval.
def logbounds(t):
    assert 1 <= t <= 3
    x = (t - 1) / (t + 1)
    term = x
    s = Q(0)
    for j in range(45):
        s += 2 * term / (2 * j + 1)
        term *= x * x
    return s, s + 2 * term / (91 * (1 - x * x))


two, three = logbounds(Q(2)), logbounds(Q(3))
p0, p1 = Q(630929753571457437, 10 ** 18), Q(630929753571457438, 10 ** 18)
assert (
    Q(630929752, 10 ** 9)
    < p0
    < two[0] / three[1]
    < two[1] / three[0]
    < p1
    < Q(630929755, 10 ** 9)
)


def ent(p, i):
    return p * logbounds(1 / p)[i] + (1 - p) * logbounds(1 / (1 - p))[i]


lo, hi = Q(51764841881051, 10 ** 14), Q(51764841881052, 10 ** 14)
assert logbounds(1 / lo)[0] > ent(p0, 1) and logbounds(1 / hi)[1] < ent(p1, 0)
assert 250 * c < 483 * lo
for name, x, y in (
    ("beta", lo, hi),
    ("483 beta / 250", lo * 483 / 250, hi * 483 / 250),
    ("best ratio times beta", lo * min(ratios)[0], hi * min(ratios)[0]),
):
    print(
        name, x, y, "outward bounds times 10^13", (x * 10 ** 13) // 1, -((-y * 10 ** 13) // 1)
    )
print("PASS")
