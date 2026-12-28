# Critical Weights and the 2-Adic Dimension of Collatz Records

**Yakun Wang** · 28 December 2026

[Hexagon v1](https://hexagonmath.org/2612.10504v1) · [Paper (PDF)](paper/main.pdf) · [Single-file TeX](paper/main.tex) · [Verification index](verification.md) · [Lean project](lean/Weights.lean) · [GitHub repository](https://github.com/wyakun/collatz-papers) · [Integer verification](checks/README.md) · [Verification results](results/README.md)

Which positive odd integers ever appear as the least starts of winning Collatz histories? How large is the set of $2$-adic starts for which every nonempty prefix of the infinite gap sequence is a record?

For example, $3$ is the least start of the one-gap record $(1)$. After two odd steps, $3$ and $1$ both reach $1$. Their words $(1,4)$ and $(2,2)$ have intercepts $5/32$ and $7/16$, respectively. The label $3$ drops out, but the prefix $(1)$ extends to the infinite record path of $-1$ in $\mathbb Z_2$.

Write $\pi=\log_3 2$ and let $\theta=H_2(\pi)=0.949955527\ldots$ be the binary entropy at $\pi$. The same exponent governs the count of distinct labels and the Hausdorff dimension of the infinite paths. The transition of the partition sum occurs at the larger exponent $s_c=-\log_2(1-\pi)$.

**2020 Mathematics Subject Classification** · Primary 11B37. Secondary 11K55, 28A78, 60G50.

**Keywords** · Collatz map, inverse histories, intercept records, critical exponents, Hausdorff measure, $2$-adic integers.

## Main results

* [All labels](verification.md#r1-1). Count a start only once, including those later eliminated. The count up to $Y$ and the number of labels whose largest score is at least $1/Y$ are both of order $Y^\theta(\log Y)^{-3/2}$. The series of inverse powers and the series of powers of the largest scores both converge at $\theta$. Their tails above $Y$, ordered by the starting integer, have order $(\log Y)^{-1/2}$.
* [Infinite records](verification.md#r1-2). The set $\mathcal K$ of $2$-adic starts that win at every depth has Hausdorff dimension $\theta$ and zero $\theta$-dimensional measure. The same holds for a subset with uniformly positive advantage whose logarithmic gain is eventually positive and grows as $n^{1/2+o(1)}$. For every $q\in[\pi,1]$, the [level of gain](verification.md#r9-3) $X_n/n\to\log 3-(\log 2)/q$ has dimension $H_2(q)$, even with a suitable positive lower bound on all advantages. The [finer measures](verification.md#r9-1) distinguish several gauges. Existence of a positive integer in the rising subset remains open.
* [Ordinary integer paths](verification.md#r9-4). On the paths with $\sum_{j\ge0}e^{-X_j}<\infty$ the dimension is $\theta$ and the critical measure is zero. This set contains a positive integer if and only if there is a nonrepeating orbit of a positive odd integer. A nontrivial cycle on positive odd integers exists if and only if some integer $x>1$ in $\mathcal K$ has $\limsup X_n/n<0$. Neither existence question is settled.
* [The lowest gain rate](verification.md#r1-5). The least limiting value of $X_n/n$ is $v_-=\log 3-\tfrac94\log 2$. The point $15/431$ attains it with advantage $5/27$ from depth five onwards. Even the set where $\liminf X_n/n=v_-$ has dimension zero. It contains no positive integer. At every positive depth [the maximum duration of a record](verification.md#r10-1) is $\lfloor(9n-1)/4\rfloor$, also the least exponent of a common binary denominator of the intercept table. At depths $4q+1$ the maximizing word is [unique](verification.md#r10-2).
* [Weighted records](verification.md#r1-3). Give each record with $n$ odd steps and $S$ divisions by two the weight $2^{-sS}$. Let $Z_n(s)$ be the sum of these weights. The same orders hold for the sums of $x^{-s}$ and $\mu_n(x)^s$ over newly appearing labels $x$. Here $\mu_n(x)$ is the increase in maximum energy at the endpoint reached from $x$. The number $\varepsilon_0>0$ is fixed and the constants may depend on $s$.

| Range | Order of $Z_n(s)$ |
|---|---|
| $\theta-\varepsilon_0\le s<s_c$ | $3^{(\theta-s)n}(n+1)^{-3/2}$ |
| $s=s_c$ | $(2^{s_c}-1)^{-n}(n+1)^{-1/2}$ |
| $s>s_c$ | $(2^s-1)^{-n}$ |

For independent geometric gaps of parameter $q$, [survival](verification.md#r1-4) has an exponential upper bound below $\pi$, order $(n+1)^{-1/2}$ at $\pi$ and positive limiting probability above $\pi$. The [moment at $\theta$](verification.md#r5-5) also controls downward excursions before the terminal time. It gives a bound for arrivals over **all** durations.

Theorem 3.4 of [Optimal Inverse Histories](../optimal-histories/) proves strict decrease at every positive depth after adding a correction for future arrivals. At $s=1$ we compare the new mass $B_{n+1}$ with the loss $\mathcal L_n$ on old labels estimated in [Digit Laws](../critical-records/). The ratio $B_{n+1}/\mathcal L_n$ is $O(1/n)$. Thus the total score itself [eventually decreases strictly](verification.md#r7-3). No numerical onset is given.

## Formal verification

**All 33 numbered results have Lean 4 proofs**, with the explicit inputs below where needed. Of these results, 21 use none of the three inputs. Seven have independent parts and parts that use I. Four use I alone. Only [Corollary 7.3](verification.md#r7-3) uses all three. The [verification index](verification.md) gives the breakdown by result. [Contracts.lean](lean/Audit/Contracts.lean) checks the conventions and the exact hypotheses of the principal results.

| Input | Status and scope |
|---|---|
| I | [`Grid.Certificate`](lean/Weights/Arithmetic.lean) asserts the existence of a bounded table of natural numbers satisfying the two families of integer inequalities in Section 6. [Exact integer computations](checks/README.md) check a witness outside Lean. Lean checks the conversion from the [byte format](lean/Weights/Wire.lean), [bounds for integer operations](lean/Weights/Bounds.lean), the [23,177 checker parameters](lean/Weights/Packet.lean), the [22-bit alternative](lean/Weights/Packed.lean) and the mathematical deductions. |
| S | [`Schlickewei23`](../fourier-rees/lean/Collatz/Subspace/External.lean), the specialization of the Subspace Theorem used for digit laws. |
| L | [`BLS`](../fourier-rees/lean/Collatz/Separation/External.lean), the lower bound for linear forms in $\log 2,\log 3,1$ with exponent $4.116201$. |

Only the application to total decrease imports S and L as hypotheses. The [application of the loss estimate](lean/Weights/Loss.lean) uses the earlier theorem with these two parameters. I is needed for the sharp upper bound at $\theta$, the extension past it, the critical label estimates and the upper bounds for the full tree at $\theta$. The strict potential inequality and the renewal and moment estimates are **proved** from I. No analytic estimate is included in I. A [four-residue test](verification.md#r6-1) proves independently that no potential in this one-bit argument can depend on height alone, even on the admissible states. This does not prove that the particular grid or its depth is necessary.

The [gain thresholds](verification.md#r9-2) localize the dimension question. Paths with $\limsup X_n/n\ge0$ already have dimension $\theta$. The set with $X_n\ge-\log(n+1)/(2p)$ infinitely often has that same dimension and zero critical measure. These conclusions and the strict drop in dimension for fixed positive linear deviations are unconditional. The corresponding drop for negative deviations uses I.

The ordinary integer tests, the three survival results, a [left neighbourhood of the transition](verification.md#r3-3), [the strict upper bound $s_c/(1+p)<29/30$](verification.md#r3-4) for the dimension, the dimension and critical nullity of the rising subset, the whole spectrum of nonnegative gain rates, the sharp duration and denominator at every depth, both conclusions at the lowest gain rate and the lower bounds for the counts and dimension are independent of all three inputs. So is the convergence of both series for every power at or above some $s_0<s_c/(1+p)$, where $p=s_c-\theta$. Neither the arithmetic computations nor the Lean statements decide the Collatz conjecture.

## Related papers on Hexagon

| Paper by Yakun Wang | Relation to this article |
|---|---|
| [Optimal Inverse Histories and Component Energies for the Collatz Map](https://hexagonmath.org/2612.09500v1) | The tables of winning histories, their scores and the limiting masses. |
| [Digit Laws for Record Inverse Histories of the Collatz Map](https://hexagonmath.org/2612.08529v1) | Record counts in a fixed band, comparisons with shorter histories and the loss on old labels. |
| [First Descent from Shifted Powers under the Collatz Map](https://hexagonmath.org/2612.06536v1) | Bernoulli walk estimates used in the survival argument. |
| [Joint Residue Laws for Collatz Words and Two Conjectures of Rees](https://hexagonmath.org/2612.07147v1) | Lean modules and the two Diophantine inputs used in the proof of the old-label loss bound. |
| [Algebraic Independence at the Last Crossings of Collatz Trajectories](https://hexagonmath.org/2612.10223v1) | A separate study of trajectory histories at different scales. The proofs and build here are independent of it. |

## Building and checking

The [saved results](results/README.md) include the [statement links](results/claims.tsv), [axiom and premise inventory](results/axioms.tsv), [Lean audit reports](results/README.md#proof-checks) and [arithmetic results for both platforms](results/README.md#numerical-checks). From this directory, `python -B checks/results.py` checks the recorded values, inventories and source hashes without invoking Lean or generating the large table. For just the TSV files and statement links, add `--index-only`. The separate `python -B checks/results_test.py` checks each source location and rejects altered summaries.

Keep the sibling directories `shifted-powers`, `fourier-rees`, `critical-records`, `optimal-histories` and `record-laws` together. No other paper project is required. Only the Lean sources and version files of the four companions are needed. The build uses the existing module names. The [Lake file](lean/lakefile.toml) selects the source roots, including thirteen modules specific to `shifted-powers`.

The toolchain is Lean 4.36.0 and the Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0). Use Python 3.10 or later. From `record-laws/` run

```sh
python -B checks/build.py --check
cd lean
lake exe cache get
lake build
cd ..
python -B checks/verification_index.py
python -B checks/audit.py --all --artifacts
python -B checks/bodies.py
python -B checks/tables.py
python -B checks/independent/layout.py
python -B checks/independent/scalar.py
python -B checks/packet.py
python -B checks/reproduce.py
```

On a machine with the locked dependencies and compiled Mathlib files already available, omit `lake exe cache get`. The command `python -B checks/build.py` combines the source check and `lake build`. It checks the five dependency locks without updating them. The [integer verification guide](checks/README.md) gives the C++17 build commands and the **full** calculation. The packet check generates 232 Lean proofs for all header values and uses kernel reduction. The last command above compares the small multiplier packets only.

* `python -B checks/artifacts.py --show` recomputes the Lake file hashes of each project module's source and its three compiled `olean` files. The option `--artifacts` above runs this comparison before auditing. Use it after a regular Lake build. A clean manual compilation without Lake traces can use `--all` by itself.
* `python -B checks/audit.py --all --show` also prints the types, definitions, direct occurrences of I, S and L, and individual `#print axioms` reports. The audit checks all visible declarations in the imported project modules, including generated declarations, against `propext`, `Classical.choice` and `Quot.sound`. An axiom report by itself does not check a theorem's hypotheses.
* `python -B checks/bodies.py --show` imports the private parts of the project modules. It follows dependencies in proof bodies as well as in types, project definitions and constructors. It checks whether a project declaration in the article uses I, S or L without naming that input in its type.
* The [statement audit](lean/Audit/Main.lean) and [definition audit](lean/Audit/Definitions.lean) can also be run directly with `lake env lean Audit/Main.lean` and `lake env lean Audit/Definitions.lean` from `lean/`. The main audit records a normalized digest for each TeX statement and a digest of the whole TeX file, including macros. After editing the sources, review the mapping in `checks/verification_index.py` and use `--write` to regenerate the index and those two files.
* The command `lake env leanchecker --fresh -v Weights` replays the project from `lean/`. A further check uses `leanexport` and `nanoda_bin` from the active Lean toolchain. From `lean/` run `lake env python -B ../checks/nanoda.py` after building. The export of the named article declarations and companion results in the index, with their dependencies, goes through a pipe. The [script](checks/nanoda.py) permits only the same three axioms.
* `python -B checks/tables.py` verifies the opening example and the short numerical table with rational arithmetic, using forward enumeration and the inverse recursion. The [independent checks](checks/independent/README.md) include a separate enumeration of all odd starts below $2^{27}$, a different traversal of the full witness, and an exact dyadic check of every depth through thirteen without rounding any losing candidate. The printed examples and the large integer input can all be checked without Lean.

To compile the manuscript from `paper/` run the following command three times. All references are in `main.tex`.

```sh
pdflatex -no-shell-escape -file-line-error -interaction=nonstopmode -halt-on-error main.tex
```

## Use of artificial intelligence

Yakun Wang initiated and directed this project and provided feedback throughout. Inspired by the constructions of the hyperreal and surreal numbers, he proposed retaining information about the arithmetic history of an integer under Collatz iteration. He also proposed studying energy through collections of trajectories and constructing competing histories by redistributing divisions by two while preserving the endpoint. The present paper grew out of the study of which starting integers appear in these comparisons and which histories continue to win at every depth.

The mathematical framework of this paper and several of its main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models substantially developed the initial ideas and carried out much of the subsequent work, including constructing, drafting, and reviewing the mathematical proofs, formalizing the results in Lean, preparing and checking the finite computations, and revising the manuscript.

Lean proofs have been completed for all numbered mathematical results in this paper, with the finite arithmetic certificate and the two external Diophantine theorems specified above taken as explicit inputs where needed. The author has not independently checked every step of the informal proofs.
