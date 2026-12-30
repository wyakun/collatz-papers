# Reproducing the checks

Run these commands from the [article directory](../README.md) with Python 3.10 or newer. Both scripts use only the standard library. The full run also requires [Lean and the pinned dependencies](../README.md#building-and-checking).

```sh
python checks/verify.py --sources-only
python checks/examples.py
python checks/verify.py
```

The last command includes the first two checks. It writes separate logs under `lean/.lake/audit/`. An error exits with nonzero status.

## Sources and proofs

[verify.py](verify.py) checks the local import graph, labels, citations, relative links and the correspondence of the 25 result headings with the [index](../verification.md). For each entry it compares the linked theorem names and source lines with the Lean inspection list. These source checks detect bookkeeping errors. The mathematical check requires building the proof terms with Lean.

* [Interfaces.lean](../lean/Interfaces.lean) tests the conventions and several complete applications, including the estimate in the abstract starting with a finite rank test.
* [Statements.lean](../lean/Statements.lean) prints the definitions and types for comparison with the paper. Its comments record the label and SHA-256 digest of each reviewed TeX statement. The digest covers the whole numbered environment, including its title and label, in UTF-8 after replacing each run of whitespace with one space. This detects changes to the statements themselves. Surrounding hypotheses and proofs require separate review.
* [Audit.lean](../lean/Audit.lean) prints the kernel axiom report for each distinct indexed declaration, including the worked example.
* [Closure.lean](../lean/Closure.lean) traverses the visible declarations in every imported article module. It checks their axiom dependencies and verifies that the only type referring directly to [`BLS`](../lean/CollatzRank/LogInput.lean) is `weighted_polynomial`. This is an explicit hypothesis in [Corollary 8.6](../verification.md#r8-6). Checking that interface does not prove the imported mathematical statement.

## Exact examples

[examples.py](examples.py) is independent of Lean. It uses integer row operations for ranks, rational elimination for the monic recurrence and leading minor, and polynomial remainders for the least period. It does not read precomputed matrices or expected trajectories from a data file.

| Check | Range and expected outcome |
| --- | --- |
| Worked example | $x=3$, $N=27$. All three ranks are six. Leading determinants are $243,-387420489,1162261467$. The first repeat has $(a,p)=(4,2)$. The five odd samples have determinant $-16$ and omit $8$. |
| Remainder tests | Seven polynomials over the rationals, with modular squaring checked against successive shifts at exponents $0$ through $24$. The 36 readouts include zero-root multiplicities $0,1,4$, constant remainders of either sign and a period of $12$. These are algebraic tests, with no assumption that such cycles occur. |
| Rank profiles | All 510 nonempty binary words of length at most eight, every legal width, and both comparisons with the rank of the cumulative power sequence. |
| Kernel readout | All three words for starts $1$ through $16$ at $160$ steps. For each of the 48 words check the size and length hypotheses, solve for the monic relation, and compare the recovered pair with the first duplicate in the direct walk. |
| Observation clocks | All subsets of times $1$ through $7$, with $0$ prepended, for the same 16 starts and $b=1,2,3$. Exactly 1,537 triples satisfy both clock inequalities. Both peak estimates are tested. |
| Rank one | For $2\le N\le9$ and $1\le x\le2^{N+1}$, check $h_N=1$ exactly when $2^N$ divides $x$ (2,040 pairs). Check the first repeat at $N+1$ for $x=2^N$. |
| All-odd prefixes | $x=2^N-1$, $1\le N\le32$. The even word vanishes, and the states increase and have rank $\min(N,2)$. |
| Block examples | $4\le s\le10$. The script constructs a positive start by a congruence and replays its parities. For $d=4s$ and $L=2(s(s+1)-1)$ it tests the ranks at $2d,L,L+1$ and the first failed equation. The last case has $d=40$, $L=218$. |

These finite tests illustrate the results and can expose implementation mistakes. The general assertions, including the rank for every intermediate length in the block construction, are proved in Lean.
