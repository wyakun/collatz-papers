"""Exact checks of internal rotations and the ordering of conditional tests.

Enumerate the global letters, including arbitrary bits after each cut.
For the product estimate, count complete tuples directly and compare with
independently computed one-block conditional errors. Only fractions are used.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions. Run Python without -O or PYTHONOPTIMIZE.")


def constant(bits):
    b = 0
    for i, x in enumerate(bits):
        if x:
            b = 3*b + (1 << i)
    return b


def angle(n, b, a):
    m = 1 << b
    return Q((-a*pow(3**n, -1, m)) % m, m)


def padding():
    count = zeros = 0
    for d in range(1, 11):
        for bits in product((0, 1), repeat=d):
            s = sum(bits)
            if not s:
                continue
            with_one = (1,)+bits
            original, padded = constant(bits), constant(with_one)
            assert padded == 3**s + 2*original
            for h, p in ((0, 0), (0, 3), (2, 0), (1, 2), (6, 5)):
                x = angle(s+h, d+p, original)
                xp = angle(s+1+h, d+1+p, padded)
                offset = angle(s+h, d+1+p, 3**s)
                assert (3*xp - x - offset) % 1 == 0
                m, n = 3**(s+h), 2**(d+p)
                y = Q((pow(n, -1, m)*original) % m, m)
                assert y-x == Q(original, n*m) < Q(1, (2**s)*(3**h)*(2**p))
                count += 1
                zeros += int(bits[0] == 0)
    return count, zeros


def interior():
    count = 0
    for length in range(1, 10):
        for bits in product((0, 1), repeat=length):
            n = sum(bits)
            full = constant(bits)
            for u, bit in enumerate(bits):
                if not bit:
                    continue
                for end in range(u+1, length+1):
                    block = bits[u:end]
                    a, r = sum(bits[:u]), sum(block)
                    c = n-a-r
                    external = 3**(r+c)*constant(bits[:u]) + (1 << end)*constant(bits[end:])
                    assert full == external + (1 << u)*3**c*constant(block)
                    for h, p in ((0, 0), (2, 1), (3, 4)):
                        b = end+p
                        global_x = angle(n+h, b, full)
                        local_x = angle(a+r+h, len(block)+p, constant(block))
                        assert global_x == (local_x + angle(n+h, b, external)) % 1
                        # Preserve the total number of ones in the denominator.
                        visible = constant(bits[:b])*3**sum(bits[b:])
                        assert global_x == angle(n+h, b, visible)
                        count += 1
    return count


def words(d, r):
    return [(1,) + tuple(int(i in pos) for i in range(1, d))
            for pos in combinations(range(1, d), r-1)]


def observation(w):
    return tuple(sum(w[i:i+2]) for i in range(1, len(w), 2))


def groups(ws):
    cells = defaultdict(list)
    for w in ws:
        cells[observation(w)].append(w)
    return list(cells.values())


def successive(parameters, start, widths, h):
    # A stage consists of its free word and a fixed string of zeroes.
    spaces = [words(d, r) for d, r, _ in parameters]
    cells = [groups(ws) for ws in spaces]
    n = sum(r for _, r, _ in parameters)
    cuts = [sum(d+p for d, _, p in parameters[:i+1]) for i in range(len(spaces))]
    total = prod(map(len, spaces))
    volume = prod(widths)

    def concatenate(tup):
        return sum((w+(0,)*p for w, (_, _, p) in zip(tup, parameters)), ())

    def inside(x, i):
        return start[i] <= x < start[i]+widths[i]

    def accepted(tup):
        b = constant(concatenate(tup))
        return all(inside(angle(n+h, cut, b), i) for i, cut in enumerate(cuts))

    errors = []
    for i, partition in enumerate(cells):
        a = sum(r for _, r, _ in parameters[:i])
        d, r, p = parameters[i]
        current = []
        for cell in partition:
            worst = Q(0)
            for hist in product(*spaces[:i]):
                shift = angle(n+h, cuts[i], constant(concatenate(hist))*3**(n-a))
                hits = 0
                for w in cell:
                    x = (shift + angle(a+r+h, d+p, constant(w))) % 1
                    hits += inside(x, i)
                worst = max(worst, abs(Q(hits, len(cell))/widths[i]-1))
            current.append(worst)
        errors.append(current)

    means = [sum(len(cell)*err for cell, err in zip(c, e))/len(ws)
             for c, e, ws in zip(cells, errors, spaces)]
    factor = prod(1+e for e in means)
    indices = [range(len(row)) for row in cells]
    weights = [lambda t: 1, lambda t: int(sum(t) % 3 == 1),
               lambda t: Q((sum(t)**2+prod(t)) % 7-3, 3)]
    left, right = Counter(), Counter()
    raw = count = 0
    for t in product(*indices):
        fibre = [row[j] for row, j in zip(cells, t)]
        size = prod(map(len, fibre))
        hits = sum(accepted(tup) for tup in product(*fibre))
        raw += hits
        growth = prod(1+row[j] for row, j in zip(errors, t))
        assert abs(Q(hits, size)-volume) <= volume*(growth-1)
        count += 1
        for j, f in enumerate(weights):
            left[j] += f(t)*hits
            right[j] += f(t)*size
    assert raw == sum(accepted(tup) for tup in product(*spaces))
    for j in range(len(weights)):
        assert abs(left[j]-volume*right[j]) <= total*volume*(factor-1)
    return total, count, len(weights)


def main():
    print("Padded blocks, cases starting at zero", *padding())
    print("Exact global rotations and truncations", interior())
    cases = []
    for h in (0, 1, 5):
        for w in (Q(1, 2), Q(3, 4), Q(1, 4), Q(1, 1)):
            for n in (1, 2, 3):
                params = [(5, 3, 1), (6, 4, 0), (5, 2, 2)][:n]
                cases.append(successive(params, [0, 1-w, (1-w)/2][:n], [w]*n, h))
    for name, values in zip(("Full word tuples", "Observation tuples", "Weighted laws"), zip(*cases)):
        print(name, sum(values))


if __name__ == "__main__":
    main()
