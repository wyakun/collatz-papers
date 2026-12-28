"""Rational coefficients for the finite certificate. Python 3.10+.

Rebuild with python -B sharp_rate.py EXECUTABLE, or emit the complete
input with --data. No floating-point comparisons enter the tests.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import ceil
from hashlib import sha256
import subprocess
import sys

P = 10**9
V = 10**8
B = H = 128
T, D = 7, 13
K = (T+2)*B
A = Q(8,25)
RHO = Q(1584962499,10**9)
PU = Q(630929755, P)
GU = Q(369070248, P)
U = Q(29,25)
grid = [Q((B+i%B) << (i//B),4*B) for i in range(K+1)]


def ceiling(x, y):
    """The least m with x**41 * y**84 <= m**84."""
    left = x.numerator**41 * y.numerator**84
    right = x.denominator**41 * y.denominator**84
    lo, hi = 0, 2*P
    while lo+1 < hi:
        m = (lo+hi)//2
        if left <= right*m**84:
            hi = m
        else:
            lo = m
    assert right*(hi-1)**84 < left <= right*hi**84
    return hi


def packet():
    # Positive atanh series, then the geometric tail from t**41.
    def logs(x):
        t = Q(x-1, x+1)
        lo = 2*sum(t**j/j for j in range(1,41,2))
        return lo, lo+2*t**41/(41*(1-t*t))
    a,b = logs(2)
    c,d = logs(3)
    assert RHO < c/b < d/a < Q(1584962502,P)
    assert Q(630929752,P) < a/d < b/c < PU
    assert (RHO-1)**84 * 3**41 > 1
    assert 1/RHO < PU
    assert 1-1/Q(1584962502,10**9) < GU
    assert grid[0] == Q(1,4) and grid[-1] == H
    assert all(a < b for a,b in zip(grid, grid[1:]))
    assert 4*(3*H+1) < 2**(T+4)
    data = [D, B, T]
    for i,x in enumerate(grid):
        y = (3*x+1)/2
        data.append(ceil(V*(1-A/y)) if y>H else 0)
        base = 1+1/(3*grid[max(0,i-1)])
        mul = [ceiling(base,P*PU*GU**j) for j in range(T+3)]
        assert sum(mul) < 2*P
        data.extend(mul)
    data.extend(ceil(P*GU**j) for j in range(T+2))
    return " ".join(map(str,data))+"\n"


def verify(text):
    caps = [tuple(map(int,line.split())) for line in text.splitlines()]
    assert [i for i,m in caps] == list(range(K-B+1,K+1))
    for i,m in caps:
        assert 0 < m < 6*P*V
        print("CAP",i,m)
    lower,i = min(((RHO-Q(m,P*V))*grid[i-1],i) for i,m in caps)
    print("minimum tail coefficient",lower, "at",i,float(lower))
    cost = Q(2)*U*Q(630929752,P)*H/(3*H+1)-Q(41,252)-A
    print("large-height margin",cost,float(cost))
    assert lower>U and cost>Q(1,500) and A+2*(1-PU)*U >= U
    print("PASS")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python -B sharp_rate.py EXECUTABLE (or --data)")
    data = packet().encode("ascii")
    if sys.argv[1] == "--data":
        sys.stdout.buffer.write(data)
        return
    print("D B T A sweeps slack warm",D,B,T,A,198,35,65,flush=True)
    print("input SHA256",sha256(data).hexdigest(),flush=True)
    job = subprocess.run([str(Path(sys.argv[1]).resolve()),"198","35","65"],
                         input=data, check=True, stdout=subprocess.PIPE)
    verify(job.stdout.decode("ascii"))


if __name__ == "__main__":
    main()
