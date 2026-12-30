"""Exact examples and finite regression tests for the Hankel-rank paper.

Run with Python 3.10 or later. No package, file download or randomness is used.
These computations do not enter any of the proof terms.
"""

from fractions import Fraction
from itertools import product
from math import gcd, lcm


def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def trajectory(x, n):
    a = [x]
    for _ in range(n):
        v = a[-1]
        a.append((3 * v + 1) // 2 if v % 2 else v // 2)
    return a


def tables(a):
    odd, even = [], []
    c = 1
    for v in a[:-1]:
        odd.append(c if v % 2 else 0)
        even.append(0 if v % 2 else 3 * c)
        if v % 2 == 0:
            c *= 3
    return odd, even


def hankel(word, width):
    return [word[i:i + width + 1] for i in range(len(word) - width)]


def rank(rows):
    """Exact row reduction, with a positive gcd removed after each operation."""
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = v
                break
            w = basis[j]
            d = gcd(w[j], v[j])
            s, t = w[j] // d, v[j] // d
            v = [s * a - t * b for a, b in zip(v, w)]
            g = gcd(*v)
            if g > 1:
                v = [a // g for a in v]
    return len(basis)


def central(word):
    return rank(hankel(word, (len(word) - 1) // 2)) if word else 0


def monic_relation(word, k):
    """Use only the first 2k entries. Elimination also gives the leading minor."""
    rows = [list(map(Fraction, r)) for r in hankel(word[:2*k], k)]
    require(len(rows) == k, len(word), k)
    det = Fraction(1)
    for j in range(k):
        i = next(i for i in range(j, k) if rows[i][j])
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            det = -det
        d = rows[j][j]
        det *= d
        rows[j] = [a / d for a in rows[j]]
        for i in range(k):
            if i != j:
                c = rows[i][j]
                rows[i] = [a - c * b for a, b in zip(rows[i], rows[j])]
    return [-r[-1] for r in rows] + [Fraction(1)], det


def kills(word, poly):
    return all(sum(a*b for a, b in zip(row, poly)) == 0
               for row in hankel(word, len(poly)-1))


def x_power_mod(t, f):
    m = len(f)-1
    require(t >= 0 and m > 0 and f[-1] == 1)

    def mulmod(u, v):
        w = [0]*(2*m)
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                w[i+j] += a*b
        for i in range(len(w)-1, m-1, -1):
            c = w[i]
            if c:
                for j, b in enumerate(f):
                    w[i-m+j] -= c*b
        require(not any(w[m:]))
        return w[:m]

    result = [1]+[0]*(m-1)
    power = mulmod([0, 1], result)
    while t:
        if t % 2:
            result = mulmod(result, power)
        t //= 2
        if t:
            power = mulmod(power, power)
    return result


def read_period(poly, weighted):
    a = next(i for i, c in enumerate(poly) if c)
    f = poly[a:]
    m = len(f)-1
    bound = (m if weighted else 1)*lcm(*range(1, 2*m+1))

    def test(q):
        c, *tail = x_power_mod(q, f)
        return not any(tail) and (c != 0 if weighted else c == 1)

    require(test(bound), poly)
    q = bound
    # All primes in the initial multiple are at most 2m.
    primes = [d for d in range(2, 2*m+1) if all(d % j for j in range(2, d))]
    while True:
        factor = next((d for d in primes if q % d == 0 and test(q//d)), None)
        if factor is None:
            break
        q //= factor
    require(test(q) and all(not test(j) for j in range(1, q)), q)
    return a, q


def remainder_tests():
    """Algebraic inputs, independent of any assertion about Collatz cycles."""
    count = 0
    for f, ordinary, scaled in (([-1, 1], 1, 1), ([1, 1], 2, 1),
                                ([1, 0, 0, 0, 1], 8, 4),
                                ([1, 1, 1, 1, 1], 5, 5),
                                ([1, 1, 2, 1, 1], 12, 12),
                                ([-2, 0, 0, 1], None, 3),
                                ([Fraction(-1, 3), 0, 1], None, 2)):
        # Compare modular squaring with multiplication by X, one step at a time.
        v = [1]+[0]*(len(f)-2)
        for t in range(25):
            require(x_power_mod(t, f) == v, f, t, v)
            v = [a-v[-1]*b for a, b in zip([0]+v[:-1], f)]
        for weighted, p in ((False, ordinary), (True, scaled)):
            if p is None:
                continue
            for a in (0, 1, 4):
                require(read_period([0]*a+f, weighted) == (a, p), f, a, p)
                count += 1
    require(count == 36)
    print(f"polynomial remainder tests: {count} algebraic readouts")


def worked_example():
    x, n, k = 3, 27, 6
    a = trajectory(x, n)
    odd, even = tables(a)
    require(n == k*(k+3)//2)
    require(2**(n-k+1) > (x+1)*3**(k-1) and 2**(n-k) > (x+1)*5**k)
    require(a[:7] == [3, 5, 8, 4, 2, 1, 2])
    for name, word, c, expected in (("states", a, 1, 3**5),
                                     ("odd", odd, 3, -(3**18)),
                                     ("even", even, 3, 3**19)):
        p, det = monic_relation(word, k)
        require(det == expected, name, det, expected)
        require(det == (word[5]-c*word[3])**4 * (word[4]*word[6]-word[5]**2), name)
        require(central(word) == k and kills(word, p), name)
        require(p == [0, 0, 0, 0, -c, 0, 1], name)
        require(read_period(p, name != "states") == (4, 2), name)
        print(f"{name}: rank {k}, leading determinant {det}, X^4(X^2-{c}), (a,p)=(4,2)")
    clock = [j for j, v in enumerate(a) if v % 2][:5]
    y = [a[j] for j in clock]
    require(clock == [0, 1, 5, 7, 9] and y == [3, 5, 1, 1, 1])
    require(central(y) == 3 and max(a[:clock[-1]+1]) == 8 and 8 not in y)
    # The 3 x 3 sample determinant needs only five samples.
    (u, v, w), (d, e, f), (g, h, i) = hankel(y, 2)
    det = u*(e*i-f*h) - v*(d*i-f*g) + w*(d*h-e*g)
    require(det == -16, det)
    print(f"odd samples: {y}, determinant {det}, actual peak 8")


def finite_profiles():
    words = 0
    for n in range(1, 9):
        for w in product((0, 1), repeat=n):
            r = central(w)
            for d in range(n):
                require(rank(hankel(w, d)) == min(d+1, n-d, r), w, d)
            # Construct C from the parity string, independently of any start.
            c = [1]
            for e in w:
                c.append(c[-1] if e else 3*c[-1])
            rc = central(c)
            for tab in tables(w + (0,)):
                rt = central(tab)
                require(rt <= rc <= rt+1, w, tab, rt, rc)
            words += 1
    # Padding at the two ends of a finite relation really is allowed.
    require(central([0, 0, 0, 1]) == 1 and kills([0, 0, 0, 1], [1, 0]))
    require(central([1, 0, 0, 0]) == 1 and kills([1, 0, 0, 0], [0, 1]))
    require(words == 510)
    print(f"rank profiles and weighted comparisons: {words} binary words, all widths")


def recovery():
    """Compare the kernel readout with the first duplicate found in a direct walk."""
    count = 0
    for x in range(1, 17):
        steps = 160
        a = trajectory(x, steps)
        seen = {}
        for i, value in enumerate(a):
            if value in seen:
                first = seen[value], i-seen[value]
                break
            seen[value] = i
        else:
            raise ArithmeticError(("no repeat in test horizon", x))
        for i, w in enumerate((a, *tables(a))):
            k = central(w)
            rhs = (x+1)*(5**k if i else 3**(k-1))
            lhs = 2**(steps-k+(0 if i else 1))
            require(k > 0 and k*(k+3)//2 <= steps and rhs < lhs, x, i, k)
            poly, det = monic_relation(w, k)
            require(det and kills(w, poly), x, i, k)
            result = read_period(poly, i != 0)
            require(result == first and sum(first) <= 2**k, x, i, result, first)
            count += 1
    require(count == 48)
    print(f"return pairs from finite kernels: {count} words, 160 steps each")


def clocks():
    count = 0
    for x in range(1, 17):
        a = trajectory(x, 7)
        for mask in range(1 << 7):
            times = [0] + [j+1 for j in range(7) if mask >> j & 1]
            y = [a[j] for j in times]
            r = central(y)
            for b in (1, 2, 3):
                if any(v-u < b or sum(w % 2 for w in a[u:v]) > b
                       for u, v in zip(times, times[1:])):
                    continue
                require(max(y)+1 <= (x+1)**3 * 2**(19*b*r), x, times, b)
                require(max(a[:times[-1]+1])+1 <= (x+1)**3 * 2**(20*b*r), x, times, b)
                count += 1
    require(count == 1537)
    print(f"admissible (start, clock, b) triples: {count}")


def from_bits(bits):
    # Solve the complete affine congruence in one step, then replay each bit.
    mul, add = 1, 0
    for j, bit in enumerate(bits):
        s = 3 if bit else 1
        mul *= s
        add = s*add + (bit << j)
    modulus = 1 << len(bits)
    x = -add*pow(mul, -1, modulus) % modulus or modulus
    a = trajectory(x, len(bits)+1)
    require([v % 2 for v in a[:len(bits)]] == bits, bits, x)
    return a


def obstructions():
    count = 0
    for n in range(2, 10):
        for x in range(1, 2*(2**n)+1):
            r = central(trajectory(x, n))
            require((r == 1) == (x % 2**n == 0), x, n, r)
            count += 1
        a = trajectory(2**n, n+1)
        require(len(set(a[:-1])) == n+1 and a[n+1] == a[n-1] == 2, n)
    require(count == 2040)
    print(f"rank-one classification: {count} pairs of starts and lengths")
    for n in range(1, 33):
        a = trajectory(2**n-1, n)
        require(all(u < v for u, v in zip(a, a[1:])) and central(a) == min(n, 2))
        require(central(tables(a)[1]) == 0)
        require(all(v+1 == 3**i*2**(n-i) for i, v in enumerate(a)))
    print("all-odd prefixes: lengths 1 through 32")
    for p in range(4, 11):
        q = p+1
        j0, d = p*q-1, 4*p
        length = 2*j0
        bits, model = [], []
        for j in range(j0+1):
            f = int((j+1) % p == 0) + int((j+1) % q == 0)
            if j < j0:
                require(f in (0, 1))
                bits.extend([f, 1-f])
            model.extend([3**j*f, 3**(j+1)*(1-f)])
        a = from_bits(bits)
        odd = tables(a)[0]
        coeff = [0]*(d+1)
        for i in range(q):
            term = 3**(q-1-i)
            coeff[2*i] -= 3**p * term
            coeff[2*i+2*p] += term
        r = central(odd[:length])
        require(2*d <= length and 8*length+16 == d*(d+4) and r == d)
        require(central(odd) == d+1 and central(odd[:2*d]) == d)
        require(kills(model, coeff) and kills(odd[:length], coeff))
        require(odd[:length] == model[:length] and model[length] == 2*3**j0)
        require(odd[length] != model[length] and not kills(odd, coeff))
        print(f"blocks: s={p}, d={d}, L={length}, ranks {r} and {d+1} at L and L+1")


if __name__ == "__main__":
    worked_example()
    remainder_tests()
    finite_profiles()
    recovery()
    clocks()
    obstructions()
    print("Exact finite checks passed.")
