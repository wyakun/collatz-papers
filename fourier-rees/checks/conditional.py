"""Finite checks of the block estimates and the two conditional averages.

Class membership, the CRT lifts, the phase increments, rotations, interval
endpoints and the number of orientations use integer or rational arithmetic.
Complex sums and trigonometric functions use double precision and the
explicit tolerance below. These checks do not estimate a linear width.
"""
from cmath import exp
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import cos, pi, prod

from fourier_rees import word_data

if not __debug__:
    raise RuntimeError("Enable assertions. Run Python without -O or PYTHONOPTIMIZE.")

TOL = 2e-10
tally = Counter()


def character(a):
    return exp(2j * pi * float(a % 1))


def coordinates(w, h, p):
    N, M, B, Z, W = word_data(w)
    P, H = 2**p, 3**h
    X = Q((-B * pow(M*H, -1, N*P)) % (N*P), N*P)
    Y = Q((B * pow(N*P, -1, M*H)) % (M*H), M*H)
    assert H*P*(Y-X) == Q(B, M*N) < Q(1, 2**sum(w))
    assert H*P*Y - Q(W, M) == H*P*X - Q(Z, N)
    return X, Y


def turn(w, j):
    return w[:j] + (w[j+1], w[j]) + w[j+2:]


def observe(w, pairs):
    covered = {i for j in pairs for i in (j, j+1)}
    return (tuple(w[j]+w[j+1] for j in pairs),
            tuple(x for i, x in enumerate(w) if i not in covered))


def coefficient(cell, X, k):
    return sum(character(k*X[w]) for w in cell) / len(cell)


def product_formula(cell, Y, pairs, h, p, k):
    w = cell[0]
    terms = []
    magnitudes = []
    for j in pairs:
        delta = Y[turn(w, j)] - Y[w]
        rank = sum(w[:j]) + 1
        order = 3**(rank+h)
        inc = Q(pow(2, -len(w)+j-p, order), order)
        assert (delta - (w[j]-w[j+1])*inc) % 1 == 0
        for z in pairs:
            if z != j:
                v = turn(w, z)
                assert (Y[turn(v, j)] - Y[v] - delta) % 1 == 0
        terms.append((1 + character(k*delta)) / 2)
        magnitudes.append(abs(cos(pi * float(k*delta % 1))))
    lhs = coefficient(cell, Y, k)
    assert abs(lhs - character(k*Y[w])*prod(terms)) <= TOL
    assert abs(abs(lhs) - prod(magnitudes)) <= TOL
    tally["cosine identities"] += 1


def block(d, s, pairs, h, p):
    fine, coarse, X, Y = defaultdict(list), defaultdict(list), {}, {}
    for ones in combinations(range(1, d), s-1):
        w = (1,) + tuple(int(i in ones) for i in range(1, d))
        X[w], Y[w] = coordinates(w, h, p)
        key = observe(w, pairs)
        fine[key].append(w)
        coarse[key[0].count(1) % 3].append(w)
    R = 4
    ks = [k for k in range(-R, R+1) if k]
    fine_total = 0
    for (weights, _), cell in fine.items():
        assert len(cell) == 2**weights.count(1)
        for k in ks:
            product_formula(cell, Y, pairs, h, p, k)
            fine_total += abs(coefficient(cell, Y, k)) * len(cell)
    # The coarser cells merge different orientation orbits.
    coarse_total = 0
    mixed_total = Counter()
    for a, cell in coarse.items():
        sigma = sum(abs(coefficient(cell, Y, k)) for k in ks)
        coarse_total += len(cell) * sigma
        tally["coarse cells"] += 1
        if sigma > 1 + TOL:
            tally["cells above one"] += 1
        err = 4 * pi * R**2 * max(float(abs(Y[w] - X[w])) for w in cell)
        Z = X if a else Y
        moved = sum(abs(coefficient(cell, Z, k)) for k in ks)
        assert moved <= sigma + err + TOL
        for k in ks:
            weight = character(Q((a+1)*k, 7)) * (1 - a/3)
            mixed_total[k] += len(cell) * weight * coefficient(cell, Y, k)
    assert sum(abs(c) for c in mixed_total.values()) <= coarse_total + TOL
    assert coarse_total <= fine_total + TOL
    tally["shifted block laws"] += 1


def rotated_windows():
    # A uniform grid with vanishing band and a singleton with large band.
    # Shifts below put points exactly at the cut and at both boundaries.
    R, F = 8, 512
    for count in (1, 1024):
        # The exact character sum of the uniform grid is 1 on multiples
        # of count and 0 elsewhere.
        sigma = 2*((F-1)//count)
        for delta in (Q(0), Q(1, R)):
            for b in (Q(-3, 4), Q(1, 8), Q(1), Q(17, 3)):
                xs = [(Q(i, count) + (-1)**i * delta + b) % 1 for i in range(count)]
                for a, w in [(0, Q(0)), (0, Q(1, 2)), (Q(1, 8), Q(7, 8)),
                             (Q(1, 4), Q(1, 2)), (0, 1)]:
                    for test in (lambda x: a < x < a+w, lambda x: a <= x <= a+w,
                                 lambda x: a <= x < a+w, lambda x: a < x <= a+w):
                        P = Q(sum(map(test, xs)), count)
                        rho = Q(1, R)
                        raw = (w*sigma + (2*(delta+rho)+Q(1, F))*(1+sigma)
                               + Q(1, 4*F*rho*rho))
                        assert abs(P-w) <= raw <= w*sigma + 6*rho*(1+sigma)
                        tally["rotated intervals"] += 1


if __name__ == "__main__":
    for d in range(3, 10):
        for s in range(1, d):
            for j0 in (1, 2):
                pairs = list(range(j0, d-1, 2))
                for h, p in ((0, 0), (2, 3), (d, 2*d)):
                    block(d, s, pairs, h, p)
    rotated_windows()
    assert 0 < tally["cells above one"] < tally["coarse cells"]
    print(dict(sorted(tally.items())))
