"""Certified rounding of the two one-sided coefficients at finite depths."""

from __future__ import annotations

import argparse
from math import ceil, floor
from fractions import Fraction as F

from rows import DEPTH, ROOT, Row, require

REPORT = ROOT / "results" / "phases.tsv"
DIRECT = 4
Q = 10**26
DIGITS = 12
H = F(3, 2)
Bounds = tuple[F, F]


def split(r: F) -> tuple[int, F]:
    """Exact r = 2**n * t with 1 <= t < 2."""
    require(r > 0, "only split positive heights")
    n = r.numerator.bit_length() - r.denominator.bit_length()
    t = r / (F(2)**n)
    if t < 1:
        n -= 1
        t *= 2
    require(1 <= t < 2, "dyadic normalization")
    return n, t


def up(n: int, d: int) -> int:
    return -(-n // d)


def log_bounds(t: F) -> tuple[int, int]:
    """Outward bounds for Q*log(t), by the series for twice atanh."""
    require(1 <= t <= 2, "range of logarithm")
    z = Q*(t-1)/(t+1)
    a, b = floor(z), ceil(z)
    a2, b2 = a*a // Q, up(b*b, Q)
    lo, hi = 0, 0
    last = 57
    for j in range(1, last, 2):
        lo += 2*a // j
        hi += up(2*b, j)
        a, b = a*a2 // Q, up(b*b2, Q)
    # Tail <= 2*(1/3)^last / (last*(1-1/9)).
    return lo, hi + up(18*Q, 8*last*3**last)


LOG2 = log_bounds(F(2))
require(LOG2[0] > 0, "positive log(2)")


def log2_bounds(t: F) -> Bounds:
    lo, hi = log_bounds(t)
    return F(lo, LOG2[1]), F(hi, LOG2[0])


def negative_coefficient(low: Bounds) -> Bounds:
    """For L >= 0, H(1/3-L) = (5/6) exp(-(3+6L)/5)."""
    a, b = low
    require(0 <= a <= b, "nonnegative lower phase mean in this sample")
    # Round w/16 outwards. On [0,1] the alternating sums through
    # degrees 19 and 20 enclose exp(-w/16).
    u = F(floor((3+6*a)*Q/5), 16*Q)
    v = F(ceil((3+6*b)*Q/5), 16*Q)
    require(0 <= u <= v <= 1, "range for the exponential")

    def series(x: F, degree: int) -> F:
        acc = F(1)
        for j in range(degree, 0, -1):
            acc = 1 - acc*x/j
        require(acc > 0, "positive partial sum")
        return F(5, 6)*acc**16

    return series(v, 19), series(u, 20)


def decimal(interval: Bounds) -> str:
    """Require an entire interval strictly inside one rounding cell."""
    a, b = (x*10**DIGITS for x in interval)
    n = round(a)
    require(2*n-1 < 2*a <= 2*b < 2*n+1, "ambiguous rounding")
    q, r = divmod(abs(n), 10**DIGITS)
    return ("-" if n < 0 else "") + f"{q}.{r:0{DIGITS}d}"


def evaluate(k: int, d: int | str, rho: Row, weight: Row) -> str:
    """Only relative weights enter, so the common denominator cancels."""
    require(len(rho.nums) == len(weight.nums) == 3**k, "level")
    total = sum(weight.nums)
    require(total > 0 and min(weight.nums) >= 0, "positive law")
    m = 0
    groups: dict[F, int] = {}
    raw: list[tuple[F, int]] = []
    for z, mass in zip(rho.nums, weight.nums):
        if not mass:
            continue
        r = F(z*2**k, rho.den*3**k)
        n, theta = split(r)
        m += n*mass
        groups[theta] = groups.get(theta, 0) + mass
        if k <= DIRECT:
            raw.append((r, mass))

    # X = k/2 + h*(n + log_2(theta)). At the phase h*log_2(t),
    # the right value adds Pr(theta > t), the left adds Pr(theta >= t).
    remaining = total
    left, right = [], []
    mean = [F(m), F(m)]
    for t, mass in sorted(groups.items()):
        log = log2_bounds(t)
        l = m + remaining
        remaining -= mass
        r0 = m + remaining
        if k <= DIRECT:
            # Check both endpoint conventions directly, without grouping.
            dl = dr = 0
            for value, p in raw:
                n, rest = split(value/t)
                dl += p*(n+1)
                dr += p*(n+int(rest > 1))
            require((dl, dr) == (l, r0), "left and right values at the cut")
        for i in (0, 1):
            mean[i] += mass*log[i]
        left.append(tuple(F(k, 2) + H*(y+F(l, total)) for y in log))
        right.append(tuple(F(k, 2) + H*(y+F(r0, total)) for y in log))
    require(remaining == 0, "account for every cell")
    shift = tuple(F(k, 2) + H*y/total for y in mean)
    high = tuple(max(v) for v in zip(*left))
    low = tuple(min(v) for v in zip(*right))
    plus = tuple(max(F(0), x-F(1, 3)) for x in high)
    minus = negative_coefficient(low)
    require(plus[0] > minus[1], "larger side in this sample")
    return "\t".join([str(k), str(d), str(len(groups))] +
                     [decimal(z) for z in (shift, low, high, plus, minus)])


def report() -> str:
    rho = [Row((1,), 1)]
    tilt = rho.copy()
    waves = []
    for j in range(DEPTH):
        rho.append(rho[-1].send(2))
        tilt.append(tilt[-1].send(4))
        waves.append(rho[j+1].sub(rho[j]).square())
    lines = ["k\td\tphases\tmean_X\tL\tU\tK_plus_over_phi0\tK_minus_over_phi0"]
    for k in range(DEPTH+1):
        for j in range(k, DEPTH):
            lines.append(evaluate(k, j-k, rho[k], waves[j].project(3**k)))
        lines.append(evaluate(k, "inf", rho[k], tilt[k]))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace results/phases.tsv")
    args = parser.parse_args()
    data = report()
    if args.write:
        REPORT.write_text(data, encoding="ascii", newline="\n")
    else:
        require(REPORT.read_text(encoding="ascii") == data, "results/phases.tsv differs")
    print(f"{DEPTH*(DEPTH+1)//2} increment rows and {DEPTH+1} tilted rows.")
    print(f"Certified {DIGITS}-place rounding. Direct phase comparisons through k={DIRECT}.")
