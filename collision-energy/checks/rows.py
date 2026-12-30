"""Exact finite checks for the ternary Syracuse law, using the standard library."""
from __future__ import annotations

import argparse
import hashlib
import math
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results" / "rows.tsv"
DEPTH = 7
DIRECT = 5


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ArithmeticError(msg)


@dataclass(frozen=True)
class Row:
    nums: tuple[int, ...]
    den: int

    def __post_init__(self) -> None:
        require(self.den > 0 and bool(self.nums), "positive denominator and nonempty row")

    def at(self, i: int) -> F:
        return F(self.nums[i % len(self.nums)], self.den)

    def mean(self) -> F:
        return F(sum(self.nums), len(self.nums) * self.den)

    def square(self) -> Row:
        return Row(tuple(x*x for x in self.nums), self.den**2)

    def project(self, size: int) -> Row:
        k, rem = divmod(len(self.nums), size)
        require(not rem and k > 0, "projection to a coarser modulus")
        return Row(tuple(sum(self.nums[i::size]) for i in range(size)), k*self.den)

    def sub(self, other: Row) -> Row:
        m = len(other.nums)
        require(len(self.nums) % m == 0, "subtraction by a compatible row")
        d = math.lcm(self.den, other.den)
        a, b = d // self.den, d // other.den
        return Row(tuple(a*x - b*other.nums[i % m] for i, x in enumerate(self.nums)), d)

    def scale(self, c: F) -> Row:
        return Row(tuple(c.numerator*x for x in self.nums), c.denominator*self.den)

    def aff_product(self, child: Row) -> Row:
        require(len(child.nums) == 3*len(self.nums), "adjacent rows")
        return Row(tuple(x*child.nums[3*i+1] for i, x in enumerate(self.nums)), self.den*child.den)

    def norm(self) -> F:
        return F(sum(map(abs, self.nums)), len(self.nums)*self.den)

    def digest(self) -> str:
        # The common denominator need not be reduced. Hash canonical fractions.
        h = hashlib.sha256()
        for x in self.nums:
            q = F(x, self.den)
            h.update(f"{q.numerator:x}/{q.denominator:x}\n".encode("ascii"))
        return h.hexdigest()

    def send(self, q: int) -> Row:
        """Transfer with failure probability 1/q, by one closed doubling cycle."""
        m = len(self.nums)
        length = 2*m
        order, data = [], []
        v = 1
        for _ in range(length):
            order.append(v)
            data.append(3*(q-1)*self.nums[((2*v-1)//3) % m] if v % 3 == 2 else 0)
            v = 2*v % (3*m)
        require(v == 1 and len(set(order)) == length, "doubling cycle")
        initial = 0
        for x in data:
            initial = q*initial + x
        base = q**length - 1
        nums = [0]*(3*m)
        run = initial
        for v, x in zip(order, data):
            nums[v] = run
            run = q*run - base*x
        require(run == initial, "closure")
        return Row(tuple(nums), self.den*base)

    def same(self, other: Row) -> bool:
        return len(self.nums) == len(other.nums) and not any(self.sub(other).nums)


def push(f: Row, q: int) -> Row:
    """Independent forward sum. Group gap lengths by their residue modulo 2m."""
    m = len(f.nums)
    out = [0]*(3*m)
    for e in range(1, 2*m+1):
        inv = pow(2, -e, 3*m)
        w = 3*(q-1)*q**(2*m-e)
        for y, a in enumerate(f.nums):
            out[(3*y+1)*inv % (3*m)] += w*a
    return Row(tuple(out), (q**(2*m)-1)*f.den)


def primitive(f: Row) -> F:
    """Direct quadratic form via the Ramanujan sum at a prime power."""
    m = len(f.nums)
    return F(sum(a*b*(m*(x == y) - (m//3)*((x-y) % (m//3) == 0))
                 for x, a in enumerate(f.nums) for y, b in enumerate(f.nums)),
             m*m*f.den*f.den)


def cut(f: Row, t: F) -> tuple[F, F, F]:
    """Capped moment, excess, and strict upper mass multiplied by t^2."""
    h = f.den*t.numerator
    v = [x*t.denominator for x in f.nums]
    unit = len(v)*(f.den*t.denominator)**2
    g = F(sum(min(x*x, h*h) for x in v), unit)
    excess = F(sum(max(x*x-h*h, 0) for x in v), unit)
    strict = F(h*h*sum(x > h for x in v), unit)
    above = F(sum(x*x for x in v if x > h), unit)
    require(g + excess == f.square().mean(), "cap plus excess")
    require(excess + strict == above, "strict upper energy")
    return g, excess, strict


def charge(f: Row, g: Row, t: F) -> F:
    """Pointwise spill at log t. Denominators are cleared before summing."""
    den = math.lcm(f.den, g.den, t.denominator)
    sf, sg, h = den // f.den, den // g.den, int(2*t*den)
    z = 0
    for i, a in enumerate(f.nums):
        x, y = sf*a, sg*g.nums[3*i+1]
        w = 6*x*y - min(3*x+y, h)**2 + min(3*x, h)**2 + min(y, h)**2
        require(0 <= w <= 9*x*y, "spill bounds")
        require(3*x+y > h or w == 0, "spill support")
        z += w
    return F(z, 3*len(f.nums)*den**2)


def decimal(x: F) -> str:
    """Twelve digits after the point, rounded to nearest with ties to even."""
    i, d = divmod(round(x*10**12), 10**12)
    return f"{i}.{d:012}"


def report() -> str:
    rho = [Row((1,), 1)]
    tilt = [Row((1,), 1)]
    delta, diff = [], []
    c = [F(1)]
    lines = ["n\tC_n\tDelta_(n-1)\tTV_(n,n)\tS_n\trho_sha256\ttilt_sha256"]
    for n in range(1, DEPTH+1):
        f, r = rho[-1], tilt[-1]
        g, s = f.send(2), r.send(4)
        rho.append(g)
        tilt.append(s)
        if n <= DIRECT:
            require(g.same(push(f, 2)) and s.same(push(r, 4)), "forward and inverse recursions")
        for v, u in ((g, f), (s, r)):
            require(v.mean() == 1 and min(v.nums) == 0, "probability")
            require(all((a == 0) == (j % 3 == 0) for j, a in enumerate(v.nums)), "units")
            require(v.project(len(u.nums)).same(u), "consistency")
        c.append(g.square().mean())
        delta.append(c[n]-c[n-1])
        diff.append(g.sub(f))
        require(diff[-1].square().mean() == delta[-1] > 0, "martingale increment")
        if n <= DIRECT:
            require(primitive(g) == delta[-1], "primitive Fourier energy")
        mix = f.aff_product(g)
        off = g.square().sub(f.square().send(4))
        require(off.same(mix.send(4).scale(F(2, 3))), "ordered products")
        require(off.mean() == delta[-1] == F(2, 3)*mix.mean(), "increment factor")
        if n >= 2:
            signed = diff[-2].aff_product(diff[-1])
            defect = diff[-1].square().sub(diff[-2].square().send(4))
            require(defect.same(signed.send(4).scale(F(2, 3))), "signed square identity")
            require(defect.norm() <= F(2, 3)*signed.norm(), "signed transport cost")
        for t in (F(1, 2), F(1), F(2), F(4), g.at(1), g.at(2)):
            a, b, _ = cut(g, t)
            u, v, _ = cut(g, 2*t)
            p, q, _ = cut(f, F(2, 3)*t)
            e = charge(f, g, t)
            require(4*a-u-3*p == 3*delta[-1]-e, "capped equation")
            require(4*b-v-3*q == e, "excess equation")
        for m in range(n+1):
            size = 3**m
            local = g.square().project(size)
            for j in range(m, n):
                local = local.sub(diff[j].square().project(size))
            require(local.same(rho[m].square()), "projected square expansion")
        # The new increment is W_(n-1)^2. Check its projected mass and
        # Cauchy--Schwarz bound at every admissible observation depth.
        square = diff[n-1].square()
        for m in range(n):
            d = (n-1) - m
            x = rho[m]
            projected = square.project(3**m)
            bound = x.square().scale(delta[d])
            require(min(bound.sub(projected).nums) >= 0, "increment envelope")
            prob = projected.scale(1/delta[n-1])
            require(min(prob.nums) >= 0 and prob.mean() == 1, "increment probability")
            # Group directly at the fine depth and after projection.
            # Matching atoms proves agreement at every strict cut.
            fine, coarse = {}, {}
            for i, a0 in enumerate(square.nums):
                key = x.nums[i % len(x.nums)]
                fine[key] = fine.get(key, 0) + a0
            for key, a0 in zip(x.nums, projected.nums):
                coarse[key] = coarse.get(key, 0) + a0
            require(fine == coarse and fine.get(0, 0) == 0, "log-height atoms")
        a = g.square()
        b = s.scale(c[-1])
        tv = a.sub(b).norm() / (2*c[-1])
        common = F(sum(min(x*b.den, y*a.den) for x, y in zip(a.nums, b.nums)),
                   len(a.nums)*a.den*b.den)
        require(common == c[-1]*(1-tv), "overlap")
        if n == 2:
            require(c[n] == F(15, 7) and delta[-1] == F(10, 21)
                    and tv == F(272, 2457), "second row example")
        lines.append("\t".join([str(n), decimal(c[n]), decimal(delta[-1]), decimal(tv),
                                decimal(common), g.digest(), s.digest()]))
    require([rho[1].at(i) for i in range(3)] == [0, 1, 2], "first law")
    require([tilt[1].at(i) for i in range(3)] == [0, F(3, 5), F(12, 5)], "first tilt")
    require(tilt[1].scale(c[1]).same(rho[1].square()), "first collision law")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace results/rows.tsv")
    args = parser.parse_args()
    data = report()
    if args.write:
        REPORT.write_text(data, encoding="ascii", newline="\n")
    else:
        require(REPORT.read_text(encoding="ascii") == data, "results/rows.tsv differs")
    print(f"Exact rows through n={DEPTH}, direct push and Fourier checks through n={DIRECT}.")
    print(f"Projected increment envelopes and height masses for {DEPTH*(DEPTH+1)//2} depth pairs.")
    print("n    C_n             Delta_(n-1)     TV_(n,n)        S_n")
    for line in data.splitlines()[1:]:
        n, *v = line.split("\t")[:5]
        print(n.ljust(5) + "  ".join(v))
