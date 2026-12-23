"""Independent finite check of two shifted-power distributions and both counts.

Bits are packed in time order, with the first input in the least significant
position. Compare whole histograms, including patterns that fail an early test.
We also test the equal-time meeting and the ladder-height recurrences.
This program uses integer iteration. It is separate from the Lean proof.
"""
from collections import Counter
from math import comb


def direct(d: int, t: int, shift: int = 1) -> tuple[Counter[int], int, int]:
    words = Counter()
    high = safe = 0
    for m in range(1 << t, 2 << t):
        x = y = m ** d - shift
        code = ones = 0
        survives = True
        for i in range(t):
            bit = x & 1
            code += bit << i
            ones += bit
            x = (3 * x + 1) // 2 if bit else x // 2
            if x == y or (x > y) != (3 ** ones > 2 ** (i + 1)):
                raise AssertionError((d, t, shift, m, i + 1))
            survives = survives and x > y
        words[code] += 1
        high += x > y
        safe += survives
    return words, high, safe


def predicted(d: int, t: int) -> Counter[int]:
    r = 1 if d % 2 else 2 + (d & -d).bit_length() - 1
    cutoff = (t + d - 1) // d
    words = Counter({(1 << t) - 1: 1 << (t - cutoff)})
    for k in range(cutoff):
        n = max(0, t - d * k - r)
        weight = 1 << (t - k - 1 - n)
        for suffix in range(1 << n):
            code = ((1 << (d * k)) - 1) | (suffix << (d * k + r))
            words[code] += weight
    return words


def count_paths(words: Counter[int], t: int) -> tuple[int, int]:
    high = safe = 0
    for code, mass in words.items():
        if 3 ** code.bit_count() <= 1 << t:
            continue
        high += mass
        if all(
            3 ** (code & ((1 << j) - 1)).bit_count() > 1 << j for j in range(1, t + 1)
        ):
            safe += mass
    return high, safe


def second_shift(d: int, t: int) -> Counter[int]:
    """Cut the prescribed prefix, then allow every suffix with equal weight."""
    r = 1 if d % 2 else 2 + (d & -d).bit_length() - 1
    cutoff = (t + d - 1) // d
    words = Counter({(1 << t) - 2: 1 << (t - cutoff)})
    for k in range(cutoff):
        if k == 0:
            prefix = "1" * r
        else:
            extra = "0" if d % 2 else "01" + "0" * (r - 2)
            prefix = "0" + "1" * (d * k - 1) + extra
        used = min(len(prefix), t)
        code = int(prefix[:used][::-1], 2)
        for suffix in range(1 << (t - used)):
            words[code | (suffix << used)] += 1 << (used - k - 1)
    return words


def advance(y: int, n: int) -> tuple[int, int]:
    count = 0
    for _ in range(n):
        count += y % 2
        y = (3 * y + 1) // 2 if y % 2 else y // 2
    return y, count


def compare_layers() -> None:
    """Count the two endpoint tests separately on every positive valuation."""
    layers = 0
    for d in range(2, 10):
        r = 1 if d % 2 else 2 + (d & -d).bit_length() - 1
        for t in range(1, 18):
            b = next(i for i in range(1, t + 1) if 3 ** i > 2 ** t)
            if b + r + 1 > t:
                continue
            before = Counter()
            after = Counter()
            for m in range(1 << t, 2 << t, 2):
                k = (m & -m).bit_length() - 1
                y = m ** d
                before[k] += advance(y - 1, t)[1] >= b + (d % 2)
                after[k] += advance(y - 2, t)[0] > y - 2
            if before != after or after[t] != 1:
                raise AssertionError(("endpoint comparison", d, t, b, before, after))
            layers += t
    print(f"Shifted endpoint counts agree on {layers} even-parameter layers.")


def check_meetings() -> None:
    for d in range(2, 13, 2):
        r = 2 + (d & -d).bit_length() - 1
        for k in range(1, 13):
            for u in range(1, 130, 2):
                x = (u << k) ** d
                n = d * k + r
                target = (((3 ** k * u) ** d - 1) >> r, d * k)
                if advance(x - 1, n) != target or advance(x - 2, n) != target:
                    raise AssertionError(("meeting", d, k, u))


def check_ladders(nmax: int) -> None:
    """Integer path counts before multiplying by the common Bernoulli mass.

    Endpoints in the original walk are stored by their time and odd count.
    No approximation to log(2)/log(3) enters the strict height tests.
    """
    up, down = [Counter({0: 1})], [Counter({0: 1})]
    for n in range(1, nmax + 1):
        for mass, positive in [(up, True), (down, False)]:
            row = Counter()
            for k in range(n + 1):
                if (3 ** k > 2 ** n) != positive:
                    continue
                row[k] = mass[n - 1][k - 1] + mass[n - 1][k]
                rhs = sum(
                    count * comb(n - j, k - u)
                    for j in range(n)
                    for u, count in mass[j].items()
                    if 0 <= k - u <= n - j and (3 ** (k - u) > 2 ** (n - j)) == positive
                )
                if n * row[k] != rhs:
                    raise AssertionError(("recurrence", positive, n, k))
            mass.append(row)
        # The minimum is unique. Check the decomposition at that point
        # without a barrier, then with several actual positive joins.
        for s0, t0 in [(0, 0), (1, 1), (2, 3), (6, 9), (12, 17)]:
            counts = Counter({0: 1})
            for i in range(1, n + 1):
                counts = Counter(
                    {
                        u: counts[u - 1] + counts[u]
                        for u in range(i + 1)
                        if not t0 or 3 ** (u + s0) > 2 ** (i + t0)
                    }
                )
            split = Counter()
            for j in range(n + 1):
                for u, a in down[j].items():
                    if t0 and 3 ** (u + s0) <= 2 ** (j + t0):
                        continue
                    for v, b in up[n - j].items():
                        split[u + v] += a * b
            if counts != split:
                raise AssertionError(("minimum", n, s0, t0))


def fair_survivors(nmax: int) -> list[int]:
    """Count positive fair words by length and final number of ones."""
    row = Counter({0: 1})
    counts = [1]
    for n in range(1, nmax + 1):
        row = Counter({k: row[k] + row[k - 1] for k in range(n + 1)
                       if 3 ** k > 2 ** n})
        counts.append(sum(row.values()))
    return counts


def main() -> None:
    sample = {2: (2572, 1152), 3: (6269, 3928), 4: (4120, 3072)}
    total = 0
    fair = fair_survivors(14)
    if fair[14] != 734:
        raise AssertionError(("fair word sample", fair[14]))
    compared = 0
    for d in range(2, 9):
        for t in range(1, 15):
            for shift, law in [(1, predicted), (2, second_shift)]:
                words, high, safe = direct(d, t, shift)
                expected = law(d, t)
                if words != expected or (high, safe) != count_paths(expected, t):
                    raise AssertionError((d, t, shift))
                if d % 2 and shift == 2:
                    if safe != fair[t]:
                        raise AssertionError(("odd second shift", d, t, safe, fair[t]))
                    compared += 1
                total += sum(words.values())
                if t == 14 and d in sample:
                    if shift == 1 and (high, safe) != sample[d]:
                        raise AssertionError((d, high, safe))
                    print(
                        f"d={d}, t={t}, shift={shift}, endpoint={high}, survival={safe}"
                    )
    print(f"Full parity histograms and both counts agree on {total:,} inputs.")
    print(f"Odd-degree second-shift survival agrees with fair words in {compared} cases.")
    compare_layers()
    check_meetings()
    check_ladders(35)
    print("Even-degree meetings and both strict ladder recurrences agree.")


if __name__ == "__main__":
    main()
