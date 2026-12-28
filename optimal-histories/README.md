# Optimal Inverse Histories and Component Energies for the Collatz Map

**Yakun Wang** · 27 December 2026

[Hexagon v1](https://hexagonmath.org/2612.09500v1) · [Paper (PDF)](paper/main.pdf) · [Single-file TeX](paper/main.tex) · [Verification index](verification.md) · [Lean project](lean/Histories.lean) · [Checks](checks/)

Fix an odd endpoint. Compare the affine intercepts of all paths ending there in at most $n$ odd steps. If the optimum increases, the starting label is unique. Keep one ternary period of endpoints and group the winning paths that intersect. What do the resulting group weights approach as $n$ increases?

The constructions of the hyperreal and surreal numbers suggested two questions. What information about arbitrarily long histories can be recovered from finite observations? Can the different ways in which an integer is reached give rise to an order structure that is invisible from its numerical value alone?

The energy of an orbit component can be recovered from the least elements of a family of well-ordered sets. The proofs use the usual order and topology of the real line.

**Keywords** · Collatz map, Syracuse map, inverse histories, orbit components, well-ordered sets, Cantor–Bendixson derivatives, total variation.

## Main results

* [Component recovery](verification.md#r1-1) gives summable variation on the starting labels. Each label's mass is eventually constant. The [observed groups](verification.md#r5-4) converge in $\ell^1$ to one positive mass per component. At each fixed pair, the presence or absence of mass eventually agrees with the limit. [The error estimate](lean/Histories/Misplaced.lean) separates changes in the label masses from incorrect group assignments.
* [Phase minima](verification.md#r1-2) identify the permanent winners, the starts that set a record at every depth. A phase has a permanent winner precisely when its minimum is strictly below the minimum over shorter histories. The difference gives the winner's exact limiting mass. [Adding shorter competitors](verification.md#r4-4) preserves the Cantor–Bendixson derivatives of every positive order through $\omega$.
* [For a given cycle](verification.md#r6-2), the product of the row factors on the cycle is at least $2^s/3^r$, where $r$ is the odd period and $s$ the total division count. A finite test eventually succeeds. From then on the factors rotate, equality holds and the active rows on the cycle give all permanent winners of the component and their exact masses. The program [checkTurn](lean/Histories/TurnCode.lean) tests every vertex, including those with inactive rows. This is distinct from the [test for an extra cycle](verification.md#r6-1).
* [An escaping component](verification.md#r5-3) has infinitely many permanent winners. Its energy is the supremum of their forward orbit sums. With a lower bound on the phase, the first positive share at or above the bound identifies a maximizing orbit. Without a lower bound, a maximizing orbit exists exactly when there is a first phase with positive share.
* [The correction](verification.md#r3-4) makes $A_n-\log(4/3)+K D_n$ strictly decreasing for each fixed $K\ge27$, using the $3/2$ moment of the increments. The limit is the excess contributed by all other components. [A rational cutoff](verification.md#r6-1) separates the extra cycle and escape sums.
* [Two extrema](verification.md#r1-3) give separate equivalent formulations of the ordinary positive-integer Collatz conjecture. Either infinitely many strict increases of the least nontrivial winning start, or infinitely many strict decreases of the largest nontrivial row factor, would suffice. Neither infinitude is proved here.
* [One endpoint](verification.md#r7-3) suffices for [testing a rise](verification.md#r8-2) once the current least start is known. [The integer algorithm](verification.md#r8-1) computes a single row through depth $N$ with $N(N+1)$ candidate pairs. A full layer has $3^n$ endpoints.

## A finite example

At depth four the two extrema come from different paths.

| Endpoint | $p_3$ | $p_4$ | Label | Factor | Path | Observed pair |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 1 | 216 | 1296 | 1 | $4/3$ | 1, 1, 1, 1, 1 | (1, 1) |
| 5 | 2304 | 18144 | 7 | $64/63$ | 7, 11, 17, 13, 5 | (7, 0) |
| 13 | 6048 | 46656 | 9 | $28/27$ | 9, 7, 11, 17, 13 | (7, 0) |

These are three of the 18 active rows. The group $(7,0)$ contains exactly 7 and 9. Its factor is $(64/63)(28/27)=256/243$. A zero in the second entry means that no return has been seen. The saved value of $p_3$ at 5 is 2304. For the old column at 59, add $2^9(59-5)$ to obtain 29952. Both nontrivial starts in this display eventually reach one. See the [proofs of the values and their changes](verification.md#r7-2).

## Formal verification

The [index](verification.md#scope) covers all 29 numbered mathematical results. The new declarations are in `Collatz.Histories`. [Results](lean/Histories/Results.lean) collects the principal statements. [Columns](lean/Histories/Columns.lean) proves convergence for the reader of two finite integer vectors. [FixedPhase](lean/Histories/FixedPhase.lean) gives a test at each fixed phase. A share strictly greater than $\log(10/9)$ is equivalent to reaching one. [Tests](lean/Histories/Tests.lean) identifies each executable criterion with the ordinary conjecture. [Meter](lean/Histories/Meter.lean) gives a second implementation of one row. [Registers](lean/Histories/Registers.lean) proves that it returns the same value, with exactly $(20N^3+55N^2+41N)/2$ operations and at most $6N+2+\mathrm{bits}(y)$ bits per primitive result. The model charges one per arithmetic or selection operation and unrolls loops for free. Compiled running times and the Python checks are outside the formalization.

There are **no external mathematical assumptions** in the main results. The imported article code comprises three elementary modules from [Digit Laws](../critical-records/README.md) and six from [Joint Residue Laws](../fourier-rees/README.md). No Diophantine input from either project is needed.

The [axiom check](lean/Audit/Closure.lean) scans the visible declarations in all 96 project modules, including generated declarations. Its allowed list is `propext`, `Classical.choice` and `Quot.sound`. The 161 [type and definition checks](lean/Audit/Contracts.lean) restate the main targets, including the underlying maps, convergence statements and criteria. An axiom list alone cannot detect a hypothesis added as an argument. Comparing a formalization with the informal mathematics still requires judgment.

## Building and checking

Keep `optimal-histories`, `critical-records` and `fourier-rees` side by side. Only the imported files, toolchain declarations and dependency locks from the two earlier articles are required. They are included in the standalone source distribution. The projects share the same lock. No separate build of the two earlier articles is needed.

The project uses Lean 4.36.0 and Mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With the pinned toolchain, Lake, Git and Python 3.10 or later, run the following from `optimal-histories/`. The Python scripts use only the standard library.

```sh
python -B checks/build.py --check
cd lean
lake exe cache get
lake build
cd ..
python -B checks/audit.py --all
python -B checks/examples.py
python -B checks/witnesses.py
python -B checks/replay.py
```

The cache command is for a fresh checkout with network access. It can be omitted if the locked dependencies and compiled Mathlib files are already present. `python -B checks/build.py` combines the source and lock checks with `lake build`. It does not update the dependency lock.

* `checks/audit.py --all --show` also prints all checked types, definitions and individual axiom lists. The [numbered result audit](lean/Audit/Main.lean) and [definition audit](lean/Audit/Definitions.lean) can be inspected directly with `lake env lean Audit/Main.lean` and `lake env lean Audit/Definitions.lean` from `lean/`. Run `python -B checks/verification_index.py` to check the links. Its optional `--write` regenerates the index and those two audit files after source edits.
* `checks/examples.py` computes inverse tables with exact rational intercepts. It checks a bounded forward search, a separate enumeration of inverse histories with extra exponents, the moment and birth bounds, the fourth-layer group product and the single-row solver. On the fixed cycle it checks equality of the cycle product from depth one and first success of the stopping test at depth two. Increase the horizons with `python -B checks/examples.py --depth 10 --forward 7 --inverse 5`. Running time grows exponentially with the depth.
* `checks/witnesses.py` reconstructs the tables from forward starts without the inverse recursion. It compares the two signed extrema on all odd starts in a finite box and checks the shortest witness at the first crossing. The extended run `python -B checks/witnesses.py --depth 7 --compare` covers 1,198,372 pairs of a start and a depth and compares every forward price with the inverse recurrence. The box grows by a factor of eight per step.
* `checks/replay.py` compares [Lean output](lean/Audit/Replay.lean) with the independent inverse calculation for all 120 rows of layers 1–4. It checks products including empty groups, membership, extrema, next-layer events, operation counts and maximum intermediate values. Finite tests cannot establish any of the infinite-occurrence conditions.

An optional independent kernel check uses `leanexport` and `nanoda_bin` from the active toolchain. After building, run `lake env python -B ../checks/nanoda.py` from `lean/`. The [script](checks/nanoda.py) sends the named declarations and the companion results in the index, together with their dependencies, to Nanoda through a local pipe. It permits the same three axioms as the Lean audit. The export with 992 roots checked by Nanoda comprises 22,816 declarations including dependencies. This check requires both binaries.

Compile the manuscript with pdfLaTeX from `paper/`. All references are in `main.tex`.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Related papers on Hexagon

[Critical Weights](https://hexagonmath.org/2612.10504v1) · [Last Crossings](https://hexagonmath.org/2612.10223v1) · [Digit Laws](https://hexagonmath.org/2612.08529v1) · [Joint Residue Laws](https://hexagonmath.org/2612.07147v1) · [First Descent](https://hexagonmath.org/2612.06536v1)

## Use of artificial intelligence

Yakun Wang initiated and directed this project and provided feedback throughout. Drawing inspiration from the constructions of the hyperreal and surreal numbers, the author proposed retaining information about the history of an integer under Collatz iteration. He also proposed exploring the definition of energy in terms of collections of trajectories and the construction of competing histories by redistributing divisions by two while preserving the endpoint.

The framework of optimal inverse histories and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models substantially developed these ideas, worked out and drafted the mathematical proofs, formalized the results in Lean, and prepared and revised the manuscript. All numbered mathematical results have been formally verified in Lean. The author has not independently checked every step of the informal proofs.
