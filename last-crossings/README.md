# Algebraic Independence at the Last Crossings of Collatz Trajectories

**Yakun Wang** · 28 December 2026

[Hexagon v1](https://hexagonmath.org/2612.10223v1) · [Paper (PDF)](paper/main.pdf) · [Single-file TeX](paper/main.tex) · [Verification index](verification.md) · [Lean project](lean/Crossings.lean) · [Theorem statements](lean/Statements.lean) · [Axioms and hypotheses](lean/Closure.lean)

On the shortcut Collatz trajectory, take the last input at or below each intermediate bit height. A one-bit change can move the selected date by many steps. We ask which tuples of these observations can satisfy sparse polynomial equations when all the equations must share one list of auxiliary parameters.

The constructions of the hyperreal and surreal numbers suggested a question about long trajectories. Which features of their arithmetic history survive rescaling? The starting values 7 and 22 both lead to 11 in a single step, yet their inverse prefix maps distinguish them. We take real limits of normalized heights and study algebraic independence of the states and inverse prefix coefficients in an ultrapower of the rationals. Even the full limiting height profile and the odd count in every aligned block can leave the set of surviving levels undetermined, as [Theorem 6.4](verification.md#r6-4) shows.

**Keywords.** Collatz map, algebraic independence, ultrapowers, Subspace Theorem, parity words, rational approximation.

## Results

* [Theorem 1.1](verification.md#r1-1) counts ordered tuples of levels robust to errors in the measured heights and independent changes of the dates. The complexity and the length of the shared list are fixed before increasing the window length. The thresholds are ineffective. The date count needs $H_0\le(1-\epsilon)N$ and $H_N\ge(\log_2 3-1)\epsilon N$.
* [Theorem 4.1](verification.md#r4-1) identifies the exceptional open intervals by rational inputs and outputs of small height for the intervening affine maps. For a scaled minimum of zero, the surviving levels below $b$ have measure at least $b/\log_2 3$, with a correction for even steps and strict improvement for almost every cutoff. For each fixed countable parameter list, almost every tuple of surviving levels has both independence properties for any product of atomless finite Borel measures. Every uncountable Borel subset of the surviving set contains a Cantor set on which both conclusions hold for all finite tuples of distinct points.
* [Theorem 5.2](verification.md#r5-2) and [Corollary 5.4](verification.md#r5-4) compare time samples at a different scale. Theorem 5.2 permits any sample containing every date with odd input and odd successor. For distinct shortcut inputs with both endpoint heights $o(N)$ the better of the shortcut and odd clocks gives base $0.73042\ldots$ and the ordinary clock gives $0.71444\ldots$. These are lower bounds raised to the tuple length, up to vanishing errors. The application to primitive cycles asserts no existence or finiteness result.
* [Theorem 6.1](verification.md#r6-1) recovers the surviving width in bits per step from minimum counts divided by $N^k$. Allow powers of 2 and 3 and fix a term bound $M\ge3$. Take the window limit first and then send the tolerance to zero. One may increase the number of parameters at fixed tuple length. One parameter per exceptional component suffices when there are finitely many. With four terms available one may take $k$-th roots as the tuple length $k$ increases, even with no parameters. At fixed $\beta>0$, three terms force every count to vanish once $(k-1)\beta\ge\log 3$, even without prime multipliers.
* [Theorem 6.4](verification.md#r6-4) constructs windows with a minimum of $N+O(1)$ bits and any prescribed relatively closed survivor set at a fixed linear profile. For $N=3\cdot4^n$ every aligned triple can have exactly two odd inputs. With one common parameter, degree one, three terms and primes $\{2,3,5,7\}$, the minimum fraction of robust tuples can tend to any prescribed $z^k$, $0\le z\le1$, even at zero tolerance.
* [Theorem 6.6](verification.md#r6-6) shows that the four-term threshold for recovery without parameters is sharp in all three counting conventions. Fix a finite prime list containing 2 and 3 and choose a prime $\ell>3$ outside it. Take $N=2m$ steps from $2^m((2\ell)^m-10)$ with $3\mid m$. No level in the limiting band from the midpoint height to the final height survives. Yet for every fixed degree bound and up to three terms, the limiting counts without parameters give the full width to the power $k$, namely $(\log_2(3)/3-1/2)^k$. With three terms and one common parameter, the finite counts on those same windows vanish as soon as $\beta N\ge\log 7$.

## Verification scope

The Lean development covers [all 20 numbered results](verification.md#numbered-results) in the article. The table distinguishes the two unproved input theorems from hypotheses on the trajectories, fields and sampling rules. The explanatory notes also cover the refinements for starts near odd powers, the fixed-start criterion, the cycle application, the all-odd obstruction and the one-parameter fraction for an initial segment.

### External inputs

[External.lean](lean/Crossings/External.lean) gives both statements as propositions. ST is the rational Subspace Theorem in [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). NP is the nonconstant, monic, characteristic-zero splitting theorem over formal power series in [Mannaa and Coquand, Theorem 1.9](https://arxiv.org/pdf/1304.6770#page=6). The project takes these as explicit inputs. Neither proof is formalized here. The reductions to these statements are included.

| Proof dependencies | Numbered results |
| --- | --- |
| Neither input | Theorem 6.4 and Lemma 6.5 |
| ST alone | Lemmas 2.1–2.3 and 3.1, Propositions 4.3 and 5.1, and Theorem 6.6 |
| ST and NP | Theorem 1.1, Lemma 3.2, Theorem 4.1, Lemma 4.2, Corollary 4.4, Theorem 5.2, Corollaries 5.3–5.4, Theorem 6.1, Corollary 6.2 and Proposition 6.3 |

The measure estimates of Theorem 4.1 are also proved separately with ST alone. The fixed-start equivalence with threshold $1/7$ and the counterexample for zero slack in Corollary 4.4 use neither input. The finite vanishing bounds in Theorem 6.1 and the upper bounds from common witnesses also use neither input. The two-point maximality assertion and the explicit single-parameter test on the windows of Theorem 6.6 also use neither input. The necessity of four terms uses ST alone. The converse uses both inputs.

### Where to start in Lean

* [Endpoint.lean](lean/Crossings/Applications/Endpoint.lean) gives `finite_trajectories_endpoint` and `independent_times_endpoint` with the terminal height bound in the paper. [FiniteResults.lean](lean/Crossings/Applications/FiniteResults.lean) gives the odd-power improvements, the parity criterion and the Bernoulli result. [Encoding.lean](lean/Crossings/Finite/Encoding.lean) connects bounded tests with specialized polynomials and parameter vectors.
* [Windows.lean](lean/Crossings/Applications/Windows.lean) gives `last_crossing_sequences`, `independent_times` and `optimal_windows` from the underlying sequences. The actual affine maps occur in [Setup.lean](lean/Crossings/Orbit/Setup.lean). The conclusion of the crossing theorem is defined in [Crossing.lean](lean/Crossings/Geometry/Crossing.lean). [MaximalPairs.lean](lean/Crossings/Applications/MaximalPairs.lean) uses only the hypotheses on pairs for maximality.
* [Components.lean](lean/Crossings/Applications/Components.lean) gives the fixed-list bounds. [Arity.lean](lean/Crossings/Applications/Arity.lean) gives the increasing-arity limit and [ParameterBudget.lean](lean/Crossings/Applications/ParameterBudget.lean) gives the parameter bound at positive tolerance.
* [Positive.lean](lean/Crossings/Sharp/Positive.lean) proves the three-term obstruction for nearby dates. [Sharp/Limit.lean](lean/Crossings/Sharp/Limit.lean) proves `three_term_counterexample`, `necessary` and `recovery_iff` for all three counting conventions.
* [Consequences.lean](lean/Crossings/Gap/Consequences.lean) gives the integral and gap statements for the sequence fields. [Last.lean](lean/Crossings/Applications/Last.lean) proves the time classification and supplies the limiting laws used in the finite arguments.
* [Specified.lean](lean/Crossings/Applications/Specified.lean) proves separation at prescribed dates. [Clocks.lean](lean/Crossings/Applications/Clocks.lean) gives the moving allowances, record samples, three clocks and applications to primitive cycles.
* [Construction.lean](lean/Crossings/PrescriptionBridge/Construction.lean) gives the construction on actual integer trajectories and [Limit.lean](lean/Crossings/Tail/Limit.lean) proves the subsequent one-parameter formula. [Example.lean](lean/Crossings/Tail/Example.lean) verifies the three-step example with phases $-10,-5,-7$.

## Building and checking

Use the article directory as the working directory. The project fixes Lean 4.36.0 and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All dependency revisions are in [lake-manifest.json](lean/lake-manifest.json). Python 3.10 or later uses only the standard library. The other Collatz papers are not build dependencies. On a new setup, `lake exe cache get` in `lean/` can fetch the matching Mathlib cache before the build.

```sh
cd lean
lake build
cd ..
python -B checks/verify.py
```

The [verification driver](checks/verify.py) checks the source inventory and links, runs the four Lean audit files, checks the full axiom reports and runs all five finite calculations including a comparison with Lean. Add `--log-dir reports` to retain command outputs or `--show` to read the selected types and definitions. The option `--index-only` checks sources, numbering and links without launching Lean. The underlying checks can also be run separately.

```sh
cd lean
lake env lean Closure.lean
lake env lean Statements.lean
lake env lean Interfaces.lean
lake env lean Audit.lean
cd ..
python -B checks/audit.py
python -B checks/finite.py
python -B checks/support.py
python -B checks/prescription.py
python -B checks/words.py --lean
python -B checks/sharpness.py
```

The standalone [axiom checker](checks/audit.py) accepts a saved UTF-8 or UTF-16 output file from `Audit.lean` as its optional argument. With no argument it invokes Lean. The only permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`. This test does not detect a mathematical premise passed as an argument. The [premise check](lean/Closure.lean) compares the two external formulas and tests the outer binder shapes of 96 designated statements. Read [the types and definitions](lean/Statements.lean) alongside the [index](verification.md) for mathematical scope.

The 22 checks in [Interfaces.lean](lean/Interfaces.lean) derive concrete statements from the imported library. For instance, `independent_actual` tests both independence conclusions on perturbed dates, `optimal_vectors` spells out the increasing-parameter formula, and `arity_vectors` checks the increasing-arity formula and its reversed order. Both formulas use a minimum over actual complex vectors. The new checks `positive_three`, `failure_at_three` and `four_exactly` cover the individual count at fixed tolerance, the example with an empty parameter list and the equivalence for universal recovery. The remaining new checks `pair_maximal_at_two` and `one_parameter_contrast` use two actual crossings and two different parameter budgets, respectively. These separate deductions do not enter the proof library.

The [finite checks](verification.md#checks) use exact arithmetic. The parity comparison evaluates `checkWord` on all words of lengths 1 to 7 for the integer caps 0, 1, 2, 3 and 5. The [sharpness calculations](checks/sharpness.py) verify exact sample trajectories, the affine intercept estimate and the two sparse polynomial arguments on finite examples. The finite computations do not address asymptotic thresholds.

### Typesetting

The single source file has an inline bibliography. From the article directory run

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
```

### Verification record

Version 5 strengthens Theorem 6.1 at fixed positive tolerance and adds Theorem 6.6 on the optimal number of terms. Run `python -B checks/verify.py --index-only` for a quick check of the index and source links.

The library contains 216 source modules below `Crossings/`, plus its import file. The audit checks 2,572 named declarations, including 2,031 public theorems and lemmas. The environment check visits 3,688 visible declarations in 217 modules, including generated declarations and the aggregate. The statement file pairs 332 type queries with their axiom reports and prints 267 definitions. All axiom reports contain only the permitted standard axioms or subsets of them.

## Related papers on Hexagon

[Critical Weights](https://hexagonmath.org/2612.10504v1) · [Optimal Inverse Histories](https://hexagonmath.org/2612.09500v1) · [Digit Laws](https://hexagonmath.org/2612.08529v1) · [Joint Residue Laws](https://hexagonmath.org/2612.07147v1) · [First Descent](https://hexagonmath.org/2612.06536v1)

## Use of artificial intelligence

Yakun Wang initiated and directed this project and provided feedback throughout. Inspired by the constructions of the hyperreal and surreal numbers, he proposed recording the arithmetic history of a Collatz trajectory beyond its current state and step count. He asked which features of that history could be retained in a scaling limit.

The mathematical framework of this paper and several of its main results emerged from discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The framework combines real limits of normalized heights with the study of algebraic independence over fields that depend on the scale. The models substantially developed the initial ideas and carried out much of the subsequent work, including constructing, drafting, and reviewing the mathematical proofs, formalizing the results in Lean, preparing the finite checks, and revising the manuscript.

Lean proofs have been completed for all numbered mathematical results in this paper, with the two external theorems specified above taken as explicit inputs where needed. The author has not independently checked every step of the informal proofs.
