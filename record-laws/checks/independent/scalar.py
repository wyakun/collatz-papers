"""Exact check of the thirteen line segments in Proposition 6.1.

Run with Python 3.10+ from any directory. This reads the manuscript table,
uses integer and rational arithmetic only, and needs no large witness.
"""
from fractions import Fraction as Q
from pathlib import Path
import re


def check(p, text):
    if not p:
        raise ValueError(text)


def read_vertices(section):
    # The proof constants are fixed here. Also require their printed values.
    compact = "".join(section.split())
    for phrase in (
        r"\mathcalD=\{1/4,1/2,5/4,7/8\}",
        r"F(s,h)>\frac{20001}{20000}F(r,h).",
        r"483\psi(t)\le250\big(\psi((3t+8)/2)+\psi(t/2)\big).",
        r"$25$points", r"minimum$157/8$at$384$.", r"$c=20001/20000$",
        r"$250c\le483\beta$", r"$(3/2)^{41}<(483\cdot630929752/(250cP_0))^{84}$",
        r"m\eta_{1024}\psi(8h)\le418cF(r,h).", r"$\psi(3)=85$",
    ):
        expected = 2 if phrase == r"$250c\le483\beta$" else 1
        check(compact.count(phrase) == expected, "Review the manuscript formula " + phrase)
    rows = re.findall(r"^\s*(t|\\psi\(t\))\s*((?:&\d+){7})\s*(?:\\\\)?$", section, re.M)
    check([label for label, _ in rows] == ["t", r"\psi(t)"]*2, "Table labels and row order")
    a, b, d, e = [[int(x) for x in r[1:].split("&")] for _, r in rows]
    xs, ys = a+d, b+e
    check(xs == [2, 3, 4, 6, 8, 12, 16, 24, 48, 96, 192, 384, 768, 8192],
          "Review the abscissae against the Lean graph")
    check(ys == [0, 85, 93, 150, 159, 202, 215, 249, 295, 340, 381, 412, 418, 0],
          "Review the ordinates against the Lean graph")
    return xs, ys


def regress(section):
    tests = [(r"\psi(t) &", "t &"), ("t    &", r"\psi(t) &"), ("&381&", "&380&"),
             ("&192&", "&96&"), ("&412&", "&"), (r"483 \psi", r"484 \psi"),
             ("{20001}{20000}", "{20002}{20000}"), ("157/8", "156/8"),
             ("c=20001/20000", "c=20001/19999"), ("630929752", "630929751")]
    for old, new in tests:
        changed = section.replace(old, new, 1)
        check(changed != section, "Bad regression edit")
        try:
            read_vertices(changed)
        except ValueError:
            continue
        raise ValueError("Accepted alteration of " + old)
    print("Rejected", len(tests), "altered manuscript excerpts")


def main():
    file = Path(__file__).resolve().parents[2] / "paper/main.tex"
    src = file.read_text(encoding="utf-8")
    sec = src.split(r"\label{prop:scalar}")
    check(len(sec) == 2, "Missing or repeated proposition")
    section = sec[1].split(r"\end{proof}", 1)[0]
    xs, ys = read_vertices(section)
    regress(section)
    check(xs == sorted(set(xs)) and xs[0] == 2 and xs[-1] == 8192, "Breakpoints")
    check(ys[0] == ys[-1] == min(ys) == 0 and max(ys) == 418, "Height bounds")

    def f(t):
        if t < 2 or t > 8192:
            return Q(0)
        for i, hi in enumerate(xs[1:]):
            if t <= hi:
                return ys[i] + (t-xs[i])*Q(ys[i+1]-ys[i], hi-xs[i])
        raise ValueError("Uncovered height")

    check(f(3) == 85, "Positive point")
    pts = {t for b in xs for t in (Q(b), Q(2*b), Q(2*b-8, 3)) if 2 <= t <= 8192}
    check(len(pts) == 25, "Partition")
    margins = []
    for t in sorted(pts):
        u, v, w = f(t), f(t/2), f((3*t+8)/2)
        gap = 250*(v+w)-483*u
        margins.append((gap, t))
        print(t, u, v, w, gap)
    check(min(margins) == (Q(157, 8), 384), "Minimum")
    check(all(s > 0 for s, t in margins), "Inconsistent comparison")
    c = Q(20001, 20000)
    check((Q(483, 250)/c * Q(630929752, 10**9))**84 > Q(3, 2)**41,
          "Multiplier bound")
    print("Breakpoints", len(pts), "minimum", *min(margins))

    M = 3**13
    group = (Q(1, 4), Q(1, 2), Q(5, 4), Q(7, 8))

    def rep(t):
        return t.numerator * pow(t.denominator, -1, M) % M

    check([rep(t) for t in group] == [398581, 797162, 398582, 597872], "Residues")
    for d in group:
        for k in range(1, 16):
            if ((1 << k)*rep(d)-1) % 3 == 0:
                p = ((1 << k)*d-1)/3
                check(p in group or (p.denominator == 1 and p >= 0), "Predecessor")
        print("Dyadic", d, "residue", rep(d))
    check((3*group[0]+1)/2 == group[3] and (3*group[1]+1)/2 == group[2]
          and group[1]/2 == group[0], "Successors")
    print("PASS")


if __name__ == "__main__":
    main()
