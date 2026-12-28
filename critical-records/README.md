# Digit Laws for Record Inverse Histories of the Collatz Map

**Yakun Wang** · 26 December 2026 · Version 1

[Hexagon v1](https://hexagonmath.org/2612.08529v1) · [Paper (PDF)](paper/main.pdf) · [Single LaTeX source](paper/main.tex) · [Lean project](lean/Records.lean) · [Verification index](verification.md) · [Build and checks](#building-and-checking)

## Which starts are selected?

For an odd start $x$ take $n$ accelerated Collatz steps to $y$. A history with $S$ divisions by two gives $y=Gx+M$, where $G=3^n2^{-S}$. At the same endpoint compare the intercept $M$ with the intercepts of **every** history of at most $n$ steps, including the empty history. Write $H_n(y)$ for their maximum. We require

$$
M=H_n(y)>H_{n-1}(y).
$$

This selects an intercept record. The selection can be strengthened by requiring $(M-H_{n-1}(y))/G\ge t$. The strict improvement is still required at $t=0$. An earlier maximum alone cannot decide the test. [Example 2.5](verification.md#r2-5) gives a 12-step history that beats every shorter competitor but loses to another 12-step history.

## Main results

Put $\rho=\log_2 3$, $\pi=1/\rho$, $\theta=-\pi\log_2\pi-(1-\pi)\log_2(1-\pi)$ and $e_n=n^{-1/2}\log^5(2+n)$. Work in a fixed sufficiently wide band $|S-\rho n|\le D$ and take $t$ between zero and a small absolute positive constant.

* **Translated intervals.** Every interval of length $3^n$ in the positive half-line contains $\asymp_D 3^{\theta n}n^{-3/2}$ such starts. With real length $Y$ one can prescribe a residue modulo $3^h$, separated internal binary windows of total width $Q$ and the next $m$ shortcut parities after $y$. For fixed normalized spacing there is $v>0$ such that the total budget is
  $$
  \rho h + Q + m+1+(\rho n-\log_2 Y)_+\le vn .
  $$
  Under the uniform law on the selected starts, before prescribing the future, every $m$-bit string has probability $2^{-m}(1+O(e_n))$. The interval can be exponentially shorter than $3^n$. See [Theorem 1.1](verification.md#r1-1) and [Corollary 9.1](verification.md#r9-1).
* **Positive mass and the boundary bits.** [Theorem 1.2](verification.md#r1-2) gives a lower bound at a single duration for each large $n$. The duration can depend on $n$. [Theorem 1.3](verification.md#r1-3) allows the digit test to vary with the duration, keeping a common volume. Passing the test changes the joint distribution of the duration and the two reserved strings by $O(e_n)$ in total variation.
* **Remaining lifetime and descent.** The probability of any record at depth $\ge n+k$ is $O(\exp(-c\min(k,m+1)))$. Fix $0<\eta<2-\rho$ and $2(\rho+\eta-1)<\sigma\le2$. When $\sigma k\le m$, the chance of $U^{n+j}x\ge 2^{-\eta j}x$ for some $J\le j\le k$ is exponentially small in $J$. See [Theorem 1.4](verification.md#r1-4). These are statements about a changing finite population of starts. They do not decide the behavior of a particular Collatz orbit.
* **Energy.** [Theorem 10.1](verification.md#r10-1) estimates a sum of logarithmic increments over dyadic ranges of least representatives. It gives a leading coefficient computable from the duration set and a lower bound on the loss at the next step. [Proposition 10.2](verification.md#r10-2) identifies the sum over a full ternary period and separates the contribution at one. The loss over old representatives leaves open the effect of new ones.

### The role of the cell volume

The probability of selecting a record on the critical count slice is small. A bound for the absolute error of replacing that selection by an invariant one can be much larger than the whole tested cell. [Theorem 6.1](verification.md#r6-1) proves the tested and untested bounds simultaneously. A first replacement compares histories of equal odd depth. A second compares strings of equal duration and rotates the tests by a signed displacement determined by the past. The same factor $w$ is retained for all tests. [The comparison proof](verification.md#the-comparison-estimate-in-lean) gives the finite estimates and the treatment of exceptional prefixes.

## What Lean verifies

For the exact count and both orbit probabilities in the normalization of the paper, start with [`Starts.translated`](lean/Records/Translated.lean#L62) and [`Starts.mainTerm`](lean/Records/Translated.lean#L24). The joint statement [`records`](lean/Records/Synthesis.lean#L64) uses common band and margin thresholds for Theorems 1.1–1.4 and 10.1. Its integer component includes real translations and intervals, the forced endpoint bit, arbitrary future strings, and varying requests of common weight. [`Gaps.count_lists`](lean/Records/ListCounts.lean#L60) relates the count on input bits to lists of actual positive exponents. The cumulative repository uses the [ballot estimates](../shifted-powers/verification.md#r3-8) from [First Descent](../shifted-powers/README.md) and the [conditional block estimate](../fourier-rees/verification.md#r6-10), coding and gap laws from [Joint Residue Laws](../fourier-rees/README.md).

The [index](verification.md#scope) covers **44 numbered mathematical statements**, with the precise dependencies, proof differences and links to declarations. The band estimates [`Band.band_mass`](lean/Records/BandMass.lean#L61), weak survival [`weak_survival`](lean/Records/WindowSurvival.lean#L120), the drift [`strong_drift`](lean/Records/Strong.lean#L22), fixed-depth density [`Starts.natural_density`](lean/Records/Density.lean#L88), and the period identity [`Energy.whole_period`](lean/Records/OldStarts.lean#L72) have no external number-theoretic hypotheses. The digit estimates and their asymptotic consequences use the two inputs below.

### Reusable statements

[Lemma 3.4](verification.md#r3-4) gives a shifted convolution bound [`shifted_convolution`](lean/Records/CommonSurvival.lean#L20) for a general nonnegative kernel. [Theorem 3.5](verification.md#r3-5) allows any nonnegative initial intercept. Both proofs are independent of the two external inputs.

[Lemma 7.1](verification.md#r7-1) gives the signed displacement and its sharp bound in [`first_displacement`](lean/Records/FirstDisplacement.lean#L113) for the first replacement, including shifts of negative sign. The counting argument can use a coarser uniform bound. The [proof comparison](verification.md#r7-3) explains the early cut.

[Theorem 10.1](verification.md#r10-1) and [Proposition 10.2](verification.md#r10-2) have separate Lean statements. The coefficient belongs to the depth of the truncated sum. Comparing consecutive totals over a full period also requires an upper bound on the contribution of newly entering representatives.

## External inputs

Both statements are explicit proof arguments. The development does not prove them or install them as Lean axioms.

1. [`Collatz.Subspace.External.Schlickewei23`](../fourier-rees/lean/Collatz/Subspace/External.lean#L38) is the two-dimensional specialization of Schlickewei's Subspace Theorem in [Bilu, *Astérisque* 317 (2008), Theorem 2.3, p. 4](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). For $r\ge1$, the nonzero distinct integers $X,Y$ satisfying $|X|\,|X-Y|\,|XY|_2\,|XY|_3\le\max(|X|,|Y|)^{-1/r}$ lie on finitely many rational lines through the origin. The input clears denominators and quantifies over dividing powers.
2. [`Collatz.Separation.External.BLS`](../fourier-rees/lean/Collatz/Separation/External.lean#L25) is [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://www.mathnet.ru/eng/cheb619). For integers $a,b,c$, the quantity $|a\log 2+b\log 3+c|$ exceeds $H^{-4.116201}$ for sufficiently large $H=\max(|a|,|b|)$. The application uses the homogeneous case.

[The earlier formalization](../fourier-rees/lean/Collatz/ExternalForms.lean) proves the equivalence of the product and divisibility formulations and handles the cutoff convention for the logarithm bound. [Closure.lean](lean/Audit/Closure.lean) checks the exact input types against their expanded Lean formulas.

## Building and checking

Keep `critical-records`, `fourier-rees` and `shifted-powers` as siblings in the repository. Only the source directories and dependency locks of the earlier articles are needed. The [Lake configuration](lean/lakefile.toml) assigns each shared module to one location. The two earlier projects do not have to be built separately. The [toolchain](lean/lean-toolchain) is Lean 4.36.0. The [lock file](lean/lake-manifest.json) pins Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with eight further dependencies.

Start in this directory. Use Python 3.10 or later with assertions enabled. The check scripts use only the standard library. Skip `lake exe cache get` if the matching Mathlib cache is already present.

~~~sh
python -B checks/build.py --check
cd lean
lake exe cache get
lake build
cd ..
python -B checks/audit.py --all
~~~

The [source check](checks/build.py) verifies the nine revisions across the three lock files, follows the local imports, checks shared sources and flags possible proof escapes. Without `--check` it also invokes `lake build`. The [combined audit](checks/audit.py) checks the index, runs the closure audit and pairs the paper statements with their axiom reports. With `--all` it covers every named article declaration, including the definitions. Add `--show` to print the types and definitions. To run the Lean audits separately, use

~~~sh
cd lean
lake env lean Audit/Main.lean
lake env lean Audit/Definitions.lean
lake env lean Audit/Closure.lean
cd ..
~~~

* [Main](lean/Audit/Main.lean) pairs `#check` and `#print axioms` in paper order. [Definitions](lean/Audit/Definitions.lean) expands the predicates, structures and external inputs.
* [Closure](lean/Audit/Closure.lean) checks the dependencies of the visible project declarations, including generated declarations, against `propext`, `Classical.choice` and `Quot.sound`. It inspects the outer premises of 51 analytic theorems separately. Explicit mathematical hypotheses are invisible to `#print axioms`.
* [Index control](checks/verification_index.py) verifies statement numbers, titles, labels, audit groups and source links. Use `--write` after editing source files to refresh the line numbers. The mathematical correspondence still requires human review.

### Compiling the article

The bibliography is included in `main.tex`. No separate bibliography processor or graphics directory is needed.

~~~sh
cd paper
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
cd ..
python -B checks/verification_index.py --aux paper/main.aux
~~~

### Finite checks

~~~sh
python -B checks/examples.py
python -B checks/integers.py
python -B checks/alignment.py
python -B checks/orbits.py
python -B checks/coefficients.py
~~~

* [Examples](checks/examples.py) verifies the loss at equal depth, all its proper prefixes, the adjacent exchange and signed terminal-digit decompositions.
* [Integer counts](checks/integers.py) computes competing maxima for the two orders, checks the terminal congruences and compares translated counts with direct iteration. The 486 additional tables for Section 9 use exact rational interval endpoints, translations up to $10^{80}+11/17$, internal digits and prescribed future strings. They compare the actual sets of starts, including their margins and the two intercept tests $h_n>1$ and $h_n>2$.
* [Alignment](checks/alignment.py) checks both signs of the time change, parity prediction, the signed displacement at successive cuts and two internal digits of the start. For Lemma 7.1 it checks the identities in 11,880 comparisons, including the dyadic denominator. In the 10,744 cases satisfying the intercept bound, it tests the sharp inequality with the actual gain ratio in place of its lower bound. Six of these cases have negative duration difference.
* [Orbits](checks/orbits.py) compares endpoint rows with least representatives before taking logarithms, checks fixed-depth discrepancies, and tests the necessary condition for fast returns with an arbitrary completion of the observed bits.
* [Coefficients](checks/coefficients.py) computes $C_n(1)$ by summing margins over gap words. After building Lean, use `python -B checks/coefficients.py --lean` to compare the first five coefficients with [`Exact.evaluate`](lean/Records/Rational.lean#L54), which enumerates starts. Its correctness theorem [`Exact.evaluate_cast`](lean/Records/Rational.lean#L101) uses no output of `#eval`.

These computations do not test asymptotic thresholds. The proofs of the numerical comparisons in the article use kernel-checked certificates.

For example, for $D=1$ both enumerations give the following values. These small examples do not require $D$ to meet the threshold of Theorem 1.2.

| $n$ | Durations | $C_n(1)$ |
| --- | --- | --- |
| 1 | 1, 2 | $1/8$ |
| 2 | 3, 4 | $5/96$ |
| 3 | 4, 5 | $3/64$ |
| 4 | 6, 7 | $49/2304$ |
| 5 | 7, 8 | $95/4608$ |

### Version 1 check results

The article has 44 numbered statements. The paper audit has 481 pairs of commands for 458 distinct names. The complete source audit checks the axiom reports for all 1,572 named declarations of this project and the two imported input definitions. The environment check covers 6,155 visible declarations in 661 project modules, including 2,468 declarations in 204 modules of this article. The only logical axioms found were `propext`, `Classical.choice` and `Quot.sound`. The outer-premise test covers 51 analytic statements. Ten are independent of the two external inputs and the other 41 require both. This count concerns the designated statements in the test, including intermediate estimates.

## Related papers on Hexagon

[Critical Weights](https://hexagonmath.org/2612.10504v1) · [Last Crossings](https://hexagonmath.org/2612.10223v1) · [Optimal Inverse Histories](https://hexagonmath.org/2612.09500v1) · [Joint Residue Laws](https://hexagonmath.org/2612.07147v1) · [First Descent](https://hexagonmath.org/2612.06536v1)

## Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas and provided feedback throughout. The core approach and several of the main results emerged through discussions between the author and OpenAI's GPT models. The models substantially extended the initial arguments, developed and drafted the mathematical proofs, formalized the results in Lean, and prepared and revised the manuscript. The Lean verification of the main results uses the two external Diophantine theorems specified above. The author has not independently checked every step of the informal proofs.
