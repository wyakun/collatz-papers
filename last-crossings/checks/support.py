"""Exhaust the binary coefficient paths of a small model of Theorem 4.1.

Even bits are tags X_h. The next bit is an unrelated monomial with exactly
the same weight. Between levels j and j+1 the only mutable coefficients
are those of X_j, X_(j+1) and its tied competitor. A change toggles a 0/1
coefficient. XOR therefore computes the support of a difference over Q.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def check(n=6):
    events = complete = right_ties = cancelled = sharp = 0
    for changes in product(range(8), repeat=n-1):
        path = [0]
        for j, c in enumerate(changes):
            delta = ((c & 1) + ((c & 6) << 1)) << (2*j)
            path.append(path[-1] ^ delta)
        whole = path[-1]
        masks = [whole & ((1 << (2*i+2))-1) for i in range(n)]
        valid = True
        for u in range(n):
            for v in range(u+2, n):
                delta = path[u] ^ path[v]
                nonendpoint = delta & ~((1 << (2*u)) | (1 << (2*v)))
                if not nonendpoint:
                    valid = False
                    continue
                events += 1
                assert not (nonendpoint & ~whole)
                assert not (nonendpoint & masks[u])
                assert (masks[v] & nonendpoint) == nonendpoint
                # A strict mask at the right endpoint would miss this witness.
                if nonendpoint == 1 << (2*v+1):
                    right_ties += 1
                if delta & ~whole:
                    cancelled += 1
        if valid:
            complete += 1
            assert all(masks.count(s) <= 2 for s in masks)
            bound = 2*(bin(whole).count("1")+1)
            assert n <= bound
            sharp += n == bound
    assert right_ties and cancelled and sharp
    print("Coefficient paths", 8**(n-1), "separating subintervals", events,
          "right ties", right_ties, "endpoint cancellations", cancelled)
    print("Surviving paths", complete, "attaining the cardinality bound", sharp)


if __name__ == "__main__":
    check()
