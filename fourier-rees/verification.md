# Verification index

**Joint Residue Laws for Collatz Words and Two Conjectures of Rees**

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Build instructions](README.md) · [Lean entry point](lean/Collatz.lean) · [Interior blocks](blocks.md)

The index covers all **58 numbered mathematical statements**. Each entry points to the statement, the audit commands, and the formal ingredients used for comparison. One paper result may use several theorems, a clause of a general statement or a step within a proof. For each of 1.2 and 1.3 a single width and threshold cover all clauses. The two options for conditioning in 1.4 and 8.4 also share a width, threshold and error constant. Run `python -B checks/audit.py --show` to print their types and axiom dependencies. The check of outer premises in [Closure](lean/Audit/Closure.lean) examines the 28 public analytic endpoints separately.

| Question | Start here |
| --- | --- |
| Which realization, which carry and which residue? | [1.1](#r1-1), [1.2](#r1-2), [2.1](#r2-1), [2.2](#r2-2), [8.2](#r8-2) |
| What can be prescribed at once? | [1.3](#r1-3), [1.4](#r1-4), [8.3](#r8-3), [8.4](#r8-4), [8.5](#r8-5) |
| Which estimates survive conditioning inside a block? | [2.5](#r2-5), [2.6](#r2-6), [6.8](#r6-8), [6.9](#r6-9), [6.10](#r6-10) |
| Where are the two external inputs used? | [4.10](#r4-10)–[4.12](#r4-12), [6.1](#r6-1)–[6.2](#r6-2), [6.7](#r6-7) |
| How does the positive sum reach the raw characters? | [2.4](#r2-4), [7.2](#r7-2), [7.5](#r7-5)–[7.7](#r7-7), [8.1](#r8-1) |
| What holds on integer intervals, and how large could the widths be? | [8.6](#r8-6), [8.7](#r8-7), [8.8](#r8-8) |

## Scope

The external statements below are **unproved in this development**. Both are Lean propositions passed as explicit proof parameters. Their use is separate from the kernel axiom report. The paper invokes them as published results. See the [input notes](README.md#external-inputs) for sources and how each statement is specialized.

- **S23** is [`Collatz.Subspace.External.Schlickewei23`](lean/Collatz/Subspace/External.lean#L38). It yields finitely many rational lines. [`Collatz.Subspace.External.schlickewei23_product`](lean/Collatz/ExternalForms.lean#L97) proves the equivalence with the three-place product bound and a finite set of rational slopes. The height comparisons and carry separation are internal.
- **BLS** is [`Collatz.Separation.External.BLS`](lean/Collatz/Separation/External.lean#L25). [`Collatz.MarkSpacing.from_bls`](lean/Collatz/MarkSpacing/Dilation.lean#L24) gives the weaker bound [`Collatz.MarkSpacing.Bound`](lean/Collatz/MarkSpacing/LogForm.lean#L20) used in the real exit argument. The latter appears as a local assumption in Section 4. No numerical starting threshold is used.
- The main outputs are conditional on these two inputs. The steps marked **Internal** need neither. **Reduction** means that the theorem explicitly takes a mathematical estimate obtained elsewhere in this development. The term **Internal** still allows the hypotheses stated in the paper, such as a variance bound, a contraction bound or a small-band hypothesis in a finite implication.

### Reading the formal statements

- **Time and probability.** [`Collatz.T`](lean/Collatz/Basic/Shortcut.lean#L20) is the shortcut map and [`Collatz.U`](lean/Collatz/Basic/Accelerated.lean#L16) returns the next odd integer on odd inputs. In [`Collatz.GapLaw.Law.Valid`](lean/Collatz/GapLaw/Probability.lean#L23), the fixed parameter is the excess $S-s$, while the geometric parameter is the mean. [`Collatz.GapLaw.prob`](lean/Collatz/GapLaw/Probability.lean#L36) uses a countable mixture. The identification with a product over gap vectors is in [8.1](#r8-1). All the events use finite words or countable samples.
- **Coordinates.** [`Collatz.Rees.Schedule.initial`](lean/Collatz/Rees/Least.lean#L21) and [`Collatz.Rees.Schedule.final`](lean/Collatz/Rees/Least.lean#L23) include the parity correction. [`Collatz.Precision.Canonical`](lean/Collatz/Precision/Tests.lean#L23), [`Collatz.Precision.Raw`](lean/Collatz/Precision/Tests.lean#L25) and [`Collatz.Precision.Actual`](lean/Collatz/Precision/Tests.lean#L18) are distinct events. Rees's binary digit test is [`Collatz.Precision.DigitTest`](lean/Collatz/Precision/Statements.lean#L24). An unrestricted raw projection gives an upper bound, since its carry is not fixed.
- **Width.** [`Collatz.Precision.Fits`](lean/Collatz/Precision/Inputs.lean#L39) compares $3^h2^p$ directly with $2^{vs}$. The combined tests insert the interval exponent and the available future bits into this bound. [`Collatz.Precision.cutoff`](lean/Collatz/Precision/Inputs.lean#L37) is one plus the floor of the radius and [`Collatz.Fourier.band`](lean/Collatz/Fourier/Sample.lean#L25) has strict endpoints and excludes zero. The eventual quantifier comes before the law, all residue classes and all tests. Constants and thresholds may depend on the positive parameters fixed outside it.
- **Conditional observations.** [`Collatz.Matching.Fibres.Cell`](lean/Collatz/Matching/Fibres.lean#L27) ranges over the image of the observation, so every cell has positive mass. [`Collatz.Matching.Fibres.Stable`](lean/Collatz/Matching/Fibres.lean#L24) uses total functions. On the support one can use [`Collatz.Matching.Fibres.restricted`](lean/Collatz/Matching/Weights.lean#L23) with an empty value outside. [`Collatz.Exchange.BlockLaw.Windows`](lean/Collatz/Exchange/BlockLaw.lean#L49) includes arbitrary endpoint conventions. The support-only form in [6.9](#r6-9) extends a coordinate by $Y$ off the current cell. The free first letter in [6.10](#r6-10) is implemented by inserting a one solely for sampling. [`Collatz.Exchange.FreeWord.unpad`](lean/Collatz/Exchange/FreeWord.lean#L59) restores the original one positions.
- **Comparison with the exposition.** In [3.3](#r3-3) and [5.5](#r5-5) the full estimates are proved before restriction to admissible paths. In [6.7](#r6-7) the formal segment argument uses these restricted estimates and a real-power inequality at an integral moment order. In [8.4](#r8-4) total variation means a uniform bound on the difference of probabilities of every event. In [8.6](#r8-6) and [8.7](#r8-7) interval lengths and translations are real. The positive part of the logarithm is encoded by two inequalities to avoid taking logs at a boundary.
- **Limits of the checks.** The index and audits check names, source links, axiom dependencies and the indicated binder profiles. The closure file also compares both input propositions with their expanded formulas. Reading the definitions and comparing the mathematical statements remains necessary. The positive estimates do not furnish explicit slopes, arbitrary post-selection, or convergence for individual Collatz trajectories.

## 1. Joint laws

<a id="r1-1"></a>

### Theorem 1.1 · Iteration from the least representative

[`thm:odd`](paper/main.tex#L138) · [Audit](lean/Audit/Main.lean#L12) · **S23 and BLS**

The event uses the iterate of the least positive realization. The scaling is by half the dyadic modulus and the tested residue must be odd.

[`Collatz.Precision.Conclusions.odd`](lean/Collatz/Precision/Conclusions.lean#L27) · [`Collatz.Rees.Schedule.actual_pair`](lean/Collatz/Rees/Least.lean#L77)

<a id="r1-2"></a>

### Theorem 1.2 · Joint residues

[`thm:joint`](paper/main.tex#L147) · [Audit](lean/Audit/Main.lean#L18) · **S23 and BLS**

The first two proofs give the canonical pair and the raw pair, respectively. The last theorem combines the two laws with one width, threshold and constant. The absolute Fourier sum is taken only for the raw pair.

[`Collatz.Precision.Conclusions.pairs`](lean/Collatz/Precision/Conclusions.lean#L34) · [`Collatz.Precision.Conclusions.unreduced`](lean/Collatz/Precision/Conclusions.lean#L53) · [`Collatz.Precision.Conclusions.joint_residues`](lean/Collatz/Precision/CommonWidth.lean#L52)

<a id="r1-3"></a>

### Theorem 1.3 · Joint residues and a real window

[`thm:window`](paper/main.tex#L190) · [Audit](lean/Audit/Main.lean#L26) · **S23 and BLS**

An interval is tested on one coordinate at a time, with an arbitrary choice of endpoints. A specified correction bit selects one canonical preimage. The last theorem gives the two clauses at the same width, including the restrictions on the actual endpoint.

[`Collatz.Precision.JointWindow.joint_window`](lean/Collatz/Precision/JointWindow.lean#L98) · [`Collatz.Precision.JointWindow.actual_window`](lean/Collatz/Precision/JointWindow.lean#L150) · [`Collatz.Precision.Conclusions.joint_windows`](lean/Collatz/Precision/CommonWidth.lean#L70)

<a id="r1-4"></a>

### Corollary 1.4 · A prescribed future word

[`cor:word`](paper/main.tex#L215) · [Audit](lean/Audit/Main.lean#L34) · **S23 and BLS**

Time zero is reserved for a forced odd bit. The starting-class result supplies the second option. The parity clause of `Predictions` includes every word of the requested length. Both conditioning events have positive probability. The last theorem takes one width and threshold for both options.

[`Collatz.Precision.JointWindow.future_word`](lean/Collatz/Precision/JointWindow.lean#L212) · [`Collatz.Continuation.starting_class`](lean/Collatz/Continuation/Main.lean#L108) · [`Collatz.Continuation.Predictions`](lean/Collatz/Continuation/Main.lean#L30) · [`Collatz.Precision.Conclusions.joint_predictions`](lean/Collatz/Precision/CommonWidth.lean#L95)

<a id="r1-5"></a>

### Theorem 1.5 · Real projections

[`thm:real`](paper/main.tex#L240) · [Audit](lean/Audit/Main.lean#L44) · **S23 and BLS**

The raw upper bound needs only containment in a closed interval on the line. The two-sided canonical estimate also needs the open interior and the unit interval bounds.

[`Collatz.Precision.Conclusions.intervals`](lean/Collatz/Precision/Conclusions.lean#L43)

## 2. Coordinates and finite smoothing

<a id="r2-1"></a>

### Lemma 2.1 · Three pairs

[`lem:coordinates`](paper/main.tex#L368) · [Audit](lean/Audit/Statements.lean#L12) · **Internal**

The digits come from compatible finite truncations. The parity bijection allows a leading zero. For positive gaps $z_i+1$, the last two declarations use the actual valuations along the odd orbit to state and prove minimality. The orbit includes the final odd endpoint. No subsequent gap is prescribed.

[`Collatz.Rees.unit`](lean/Collatz/Rees/Residues.lean#L49) · [`Collatz.Rees.block_identity`](lean/Collatz/Rees/Digits.lean#L43) · [`Collatz.Rees.Schedule.raw_pair`](lean/Collatz/Rees/Raw.lean#L54) · [`Collatz.Rees.Schedule.digit_residue`](lean/Collatz/Rees/Raw.lean#L68) · [`Collatz.Rees.Schedule.canonical_pair`](lean/Collatz/Rees/Raw.lean#L94) · [`Collatz.Rees.Schedule.Z_lift`](lean/Collatz/Rees/Raw.lean#L79) · [`Collatz.Rees.Schedule.W_lift`](lean/Collatz/Rees/Raw.lean#L91) · [`Collatz.Rees.Schedule.carry_lt`](lean/Collatz/Rees/Raw.lean#L99) · [`Collatz.Rees.Schedule.prescribed_class`](lean/Collatz/Rees/Least.lean#L47) · [`Collatz.Rees.Schedule.actual_pair`](lean/Collatz/Rees/Least.lean#L77) · [`Collatz.Rees.sample_values`](lean/Collatz/Rees/Example.lean#L22) · [`Collatz.Rees.sample_orbit`](lean/Collatz/Rees/Example.lean#L46) · [`Collatz.parity_bijective`](lean/Collatz/Basic/Parity.lean#L83) · [`Collatz.Precision.Geometric.Realizes`](lean/Collatz/Precision/Geometric.lean#L24) · [`Collatz.Precision.Geometric.least_start`](lean/Collatz/Precision/Geometric.lean#L27)

<a id="r2-2"></a>

### Lemma 2.2 · Enlarging both moduli

[`lem:circle`](paper/main.tex#L426) · [Audit](lean/Audit/Statements.lean#L44) · **Internal**

The CRT index is called `center`. Both circle representatives have the same index, with an explicit positive difference.

[`Collatz.Rees.Schedule.B_small`](lean/Collatz/Rees/Schedule.lean#L93) · [`Collatz.Rees.Schedule.center_iff`](lean/Collatz/Rees/Circle.lean#L49) · [`Collatz.Rees.Schedule.X_eq`](lean/Collatz/Rees/Coordinates.lean#L33) · [`Collatz.Rees.Schedule.Y_eq`](lean/Collatz/Rees/Coordinates.lean#L44) · [`Collatz.Rees.Schedule.X_shift`](lean/Collatz/Rees/Coordinates.lean#L55) · [`Collatz.Rees.Schedule.Y_shift`](lean/Collatz/Rees/Coordinates.lean#L62) · [`Collatz.Rees.Schedule.difference`](lean/Collatz/Rees/Coordinates.lean#L69) · [`Collatz.Rees.Schedule.compare`](lean/Collatz/Rees/Coordinates.lean#L80)

<a id="r2-3"></a>

### Lemma 2.3 · Two exchange phases

[`lem:phases`](paper/main.tex#L481) · [Audit](lean/Audit/Statements.lean#L62) · **Internal**

The swap moves the occupied site one place to the right. The new suffix length in `phases` is one less than the old one. The two changes use the same integer translate.

[`Collatz.Rees.Schedule.Swap.change_B`](lean/Collatz/Rees/Swap.lean#L62) · [`Collatz.Rees.Schedule.Swap.shift`](lean/Collatz/Rees/Phase.lean#L67) · [`Collatz.Rees.Schedule.Swap.phases`](lean/Collatz/Rees/Phase.lean#L81) · [`Collatz.Matching.formulaY`](lean/Collatz/Matching/LeftRight.lean#L33) · [`Collatz.Matching.formulaX`](lean/Collatz/Matching/LeftRight.lean#L40)

<a id="r2-4"></a>

### Theorem 2.4 · A positive estimate for exchanges

[`thm:band`](paper/main.tex#L501) · [Audit](lean/Audit/Main.lean#L48) · **S23 and BLS**

Unfold the last two propositions. The excess number of letters is the total minus the number of ones. The matching is inside the quantifier over the initial exponents here. See 6.8 for a stronger order of quantifiers on compact densities.

[`Collatz.SparseMoment.band`](lean/Collatz/SparseMoment/Main.lean#L26) · [`Collatz.Precision.Exchange`](lean/Collatz/Precision/Inputs.lean#L50) · [`Collatz.Precision.SumBound`](lean/Collatz/Precision/Inputs.lean#L44)

<a id="r2-5"></a>

### Lemma 2.5 · Averaging orientations

[`lem:orient`](paper/main.tex#L516) · [Audit](lean/Audit/Statements.lean#L74) · **Internal**

Invariance is phrased as equality of the factors (1 + exp)/2. The exact complex average precedes its norm. The general bound also permits a selection of successful pairs that depends on the word.

[`Collatz.Matching.Fibres.observed`](lean/Collatz/Matching/Observed.lean#L28) · [`Collatz.Matching.Fibres.observed_stable`](lean/Collatz/Matching/Observed.lean#L38) · [`Collatz.Matching.Fibres.agree`](lean/Collatz/Matching/Observed.lean#L63) · [`Collatz.Matching.Fibres.Invariant`](lean/Collatz/Matching/Observed.lean#L123) · [`Collatz.Matching.Fibres.of_formula`](lean/Collatz/Matching/Observed.lean#L127) · [`Collatz.Matching.Fibres.conditional_value`](lean/Collatz/Matching/Observed.lean#L147) · [`Collatz.Matching.Fibres.cosine_product`](lean/Collatz/Matching/Observed.lean#L164) · [`Collatz.Matching.Fibres.conditional_bound`](lean/Collatz/Matching/Observed.lean#L173) · [`Collatz.Matching.Fibres.single`](lean/Collatz/Matching/Fibres.lean#L81) · [`Collatz.Fourier.Sample.orbit_average`](lean/Collatz/Fourier/Orbit.lean#L52) · [`Collatz.Fourier.Sample.cancel`](lean/Collatz/Fourier/Cancellation.lean#L23)

<a id="r2-6"></a>

### Lemma 2.6 · Discrete smoothing

[`lem:smooth`](paper/main.tex#L565) · [Audit](lean/Audit/Statements.lean#L98) · **Internal**

The unsimplified discrepancy retains the factor one plus the absolute sum. The last estimate uses rotation modulo one and makes no smallness assumption on that sum.

[`Collatz.Fourier.Sample.kernel_error`](lean/Collatz/Fourier/Averages.lean#L61) · [`Collatz.Fourier.Sample.majorant`](lean/Collatz/Fourier/Discrepancy.lean#L23) · [`Collatz.Fourier.Sample.minorant`](lean/Collatz/Fourier/Discrepancy.lean#L38) · [`Collatz.Fourier.Sample.discrepancy`](lean/Collatz/Fourier/Discrepancy.lean#L61) · [`Collatz.Fourier.Sample.interval_bound`](lean/Collatz/Fourier/Scale.lean#L36) · [`Collatz.Fourier.Sample.translated`](lean/Collatz/Fourier/Translated.lean#L41)

<a id="r2-7"></a>

### Proposition 2.7 · Fixed-total tests

[`prop:tests`](paper/main.tex#L625) · [Audit](lean/Audit/Statements.lean#L112) · **Internal**

The interval estimate with the correction fixed follows from the event identity and the canonical slice. The raw projection splits at a possible integer crossing.

[`Collatz.Rees.canonical_bound`](lean/Collatz/Rees/Fixed.lean#L26) · [`Collatz.Rees.actual_bound`](lean/Collatz/Rees/ProjectionBound.lean#L21) · [`Collatz.Precision.JointWindow.slice`](lean/Collatz/Precision/JointWindow.lean#L37) · [`Collatz.Precision.JointWindow.lift_event`](lean/Collatz/Precision/JointWindow.lean#L119) · [`Collatz.Rees.raw_real_bound`](lean/Collatz/Rees/Unwrapped.lean#L22)

<a id="r2-8"></a>

### Corollary 2.8 · Canonical and actual coordinates

[`cor:canonical`](paper/main.tex#L675) · [Audit](lean/Audit/Statements.lean#L124) · **Reduction**

The scale selection and fixed-total tests use a band estimate. The later averaging over totals is separate. The band is supplied by 2.4.

[`Collatz.Precision.shrink`](lean/Collatz/Precision/Scales.lean#L61) · [`Collatz.Precision.available`](lean/Collatz/Precision/Uniform.lean#L37) · [`Collatz.Precision.Ready.canonical`](lean/Collatz/Precision/Tests.lean#L41) · [`Collatz.Precision.Ready.actual`](lean/Collatz/Precision/Tests.lean#L52) · [`Collatz.Precision.Ready.odd`](lean/Collatz/Precision/Actual.lean#L20) · [`Collatz.Precision.Ready.real_test`](lean/Collatz/Precision/Real.lean#L46) · [`Collatz.Precision.Ready.unreduced`](lean/Collatz/Precision/Real.lean#L63) · [`Collatz.Precision.JointWindow.fixed`](lean/Collatz/Precision/JointWindow.lean#L73)

## 3. Recording the carries

<a id="r3-1"></a>

### Lemma 3.1 · Encoding by a sum

[`lem:radius`](paper/main.tex#L762) · [Audit](lean/Audit/Statements.lean#L142) · **Internal**

One representative per equivalence class of equal charges and internal carries is kept. The budget for separated representatives and the bound for a late nonzero carry are separate conclusions.

[`Collatz.Watch.total_bound`](lean/Collatz/Watch/Tail.lean#L44) · [`Collatz.Watch.tag_carries`](lean/Collatz/Watch/Labels.lean#L39) · [`Collatz.Watch.label_card`](lean/Collatz/Watch/Polynomial.lean#L25) · [`Collatz.Watch.kraft`](lean/Collatz/Watch/Kraft.lean#L36) · [`Collatz.Watch.pack`](lean/Collatz/Watch/Coding.lean#L22) · [`Collatz.Watch.late`](lean/Collatz/Watch/Late.lean#L23) · [`Collatz.Watch.coding`](lean/Collatz/Watch/Coding.lean#L29)

<a id="r3-2"></a>

### Lemma 3.2 · Restarting on fresh letters

[`lem:renewal`](paper/main.tex#L809) · [Audit](lean/Audit/Statements.lean#L158) · **Internal**

Restarting uses fresh Bernoulli letters. The one-step contraction is a hypothesis of this lemma, supplied in 3.3.

[`Collatz.Watch.restart`](lean/Collatz/Watch/Windows.lean#L43) · [`Collatz.Watch.compare_first`](lean/Collatz/Watch/Window.lean#L25) · [`Collatz.Watch.compare_whole`](lean/Collatz/Watch/Window.lean#L35) · [`Collatz.Watch.iterate`](lean/Collatz/Watch/Iteration.lean#L21) · [`Collatz.Watch.restart_bound`](lean/Collatz/Watch/Iteration.lean#L40)

<a id="r3-3"></a>

### Proposition 3.3 · A single observation suffices

[`prop:single`](paper/main.tex#L827) · [Audit](lean/Audit/Statements.lean#L170) · **Reduction**

The first-scale decay hypothesis is local. The proof of `single` covers every length and every word. The later compact form restricts to admissible words for use in the moment argument.

[`Collatz.Watch.Decay.moment`](lean/Collatz/Watch/TailBound.lean#L28) · [`Collatz.Watch.InitialBound.shrink`](lean/Collatz/Watch/Discount.lean#L44) · [`Collatz.Watch.strict_factor`](lean/Collatz/Watch/Discount.lean#L52) · [`Collatz.Watch.single`](lean/Collatz/Watch/Compact.lean#L22) · [`Collatz.Watch.compact`](lean/Collatz/Watch/Compact.lean#L50) · [`Collatz.Exchange.Code`](lean/Collatz/Exchange/Inputs.lean#L24)

## 4. Two exits

<a id="r4-1"></a>

### Lemma 4.1 · Fresh digits

[`lem:digits`](paper/main.tex#L868) · [Audit](lean/Audit/Statements.lean#L184) · **Internal**

The formal period argument uses a nonnegative seed with at most one factor of two. A shifted starting exponent is absorbed into the seed by multiplying by a power of three.

[`Collatz.Digits.flip`](lean/Collatz/Digits/Shift.lean#L23) · [`Collatz.Digits.paired`](lean/Collatz/Digits/Cyclic.lean#L19) · [`Collatz.Digits.period_exceptions`](lean/Collatz/Digits/Exceptions.lean#L51) · [`Collatz.Digits.fresh_digits`](lean/Collatz/Digits/Fresh.lean#L21) · [`Collatz.BinaryExit.low_power`](lean/Collatz/BinaryExit/Fresh.lean#L21)

<a id="r4-2"></a>

### Lemma 4.2 · Translation under a binomial law

[`lem:periodic`](paper/main.tex#L902) · [Audit](lean/Audit/Statements.lean#L196) · **Internal**

The expectation is a sum over independent bits. The periodic test accepts an upper bound for one whole period, then specializes to the exceptional digit count.

[`Collatz.BinaryExit.atom_bound`](lean/Collatz/BinaryExit/Variance.lean#L41) · [`Collatz.BinaryExit.advance_many`](lean/Collatz/BinaryExit/Period.lean#L21) · [`Collatz.BinaryExit.periodic_test`](lean/Collatz/BinaryExit/Period.lean#L32) · [`Collatz.BinaryExit.fresh`](lean/Collatz/BinaryExit/Fresh.lean#L38)

<a id="r4-3"></a>

### Lemma 4.3 · Digit loss on the grid

[`lem:digitloss`](paper/main.tex#L935) · [Audit](lean/Audit/Statements.lean#L206) · **Internal**

The break is fixed by the initial numerator. In `dim_bound_fixed` only the $2(t+1)$ prefix letters are random. The suffix is an arbitrary parameter, shared by every possible prefix count. The whole-word version `dim_bound` averages that result over an independent suffix.

[`Collatz.BinaryExit.Break.unique`](lean/Collatz/BinaryExit/Uniqueness.lean#L23) · [`Collatz.BinaryExit.real_query`](lean/Collatz/BinaryExit/Phase.lean#L38) · [`Collatz.BinaryExit.white_of_hit`](lean/Collatz/BinaryExit/Phase.lean#L51) · [`Collatz.BinaryExit.hits_bound`](lean/Collatz/BinaryExit/Hits.lean#L48) · [`Collatz.BinaryExit.near_mean`](lean/Collatz/BinaryExit/Close.lean#L21) · [`Collatz.BinaryExit.pointwise`](lean/Collatz/BinaryExit/Average.lean#L34) · [`Collatz.BinaryExit.dim_bound`](lean/Collatz/BinaryExit/Average.lean#L74) · [`Collatz.BinaryExit.dim_bound_fixed`](lean/Collatz/BinaryExit/Average.lean#L62)

<a id="r4-4"></a>

### Corollary 4.4 · A long binary exit

[`lem:long`](paper/main.tex#L976) · [Audit](lean/Audit/Statements.lean#L224) · **Internal**

The test length is the dyadic scale divided by 512, rounded down. Both the general bound and its sparse specialization are given at fixed suffix as well as under the whole-word average. In the sparse case the variance hypothesis follows from the stated bias and length conditions.

[`Collatz.BinaryExit.scale_sd`](lean/Collatz/BinaryExit/Separation.lean#L46) · [`Collatz.BinaryExit.loss_bound`](lean/Collatz/BinaryExit/Scale.lean#L27) · [`Collatz.BinaryExit.dim_decay`](lean/Collatz/BinaryExit/Scale.lean#L52) · [`Collatz.BinaryExit.sparse_decay`](lean/Collatz/BinaryExit/Scale.lean#L74) · [`Collatz.BinaryExit.dim_decay_fixed`](lean/Collatz/BinaryExit/Scale.lean#L43) · [`Collatz.BinaryExit.sparse_decay_fixed`](lean/Collatz/BinaryExit/Scale.lean#L65)

<a id="r4-5"></a>

### Proposition 4.5 · The divisibility branch

[`prop:binary`](paper/main.tex#L990) · [Audit](lean/Audit/Statements.lean#L238) · **Internal**

At the cut, visibility through $r-1$ and failure of divisibility at $r$ force $r=t+1$. The deterministic break in the initial numerator fixes $t$. The first white point can occur earlier. The final identity splits off the real branch in 4.11.

[`Collatz.BinaryExit.at_cut`](lean/Collatz/BinaryExit/Uniqueness.lean#L35) · [`Collatz.BinaryExit.loss_point`](lean/Collatz/BinaryExit/Bound.lean#L28) · [`Collatz.BinaryExit.lost_bound`](lean/Collatz/BinaryExit/Indices.lean#L29) · [`Collatz.BinaryExit.binary`](lean/Collatz/BinaryExit/Decay.lean#L36) · [`Collatz.BinaryExit.split_observation`](lean/Collatz/BinaryExit/RealCut.lean#L29)

<a id="r4-6"></a>

### Lemma 4.6 · Two barrier bounds

[`lem:barriers`](paper/main.tex#L1023) · [Audit](lean/Audit/Statements.lean#L250) · **Internal**

A finite recursion and a lower bound on variance give both barrier estimates, with explicit constants for independent pairs.

[`Collatz.Barrier.energy_identity`](lean/Collatz/Barrier/Potential.lean#L19) · [`Collatz.Barrier.energy_drop`](lean/Collatz/Barrier/Potential.lean#L31) · [`Collatz.Barrier.envelope_bound`](lean/Collatz/Barrier/Horizon.lean#L22) · [`Collatz.Barrier.survival`](lean/Collatz/Barrier/Bound.lean#L33) · [`Collatz.Barrier.maximum`](lean/Collatz/Barrier/Centered.lean#L40) · [`Collatz.Barrier.pair_variance`](lean/Collatz/Barrier/Pairs.lean#L40) · [`Collatz.Barrier.barriers`](lean/Collatz/Barrier/Tests.lean#L23)

<a id="r4-7"></a>

### Lemma 4.7 · Exit atoms

[`lem:atoms`](paper/main.tex#L1070) · [Audit](lean/Audit/Statements.lean#L266) · **Internal**

The crossing event includes the exact number of ones. The prefix and reversed suffix estimates keep their dependence on the drift.

[`Collatz.Barrier.reverse_positive`](lean/Collatz/Barrier/Reversal.lean#L38) · [`Collatz.Barrier.cut_probability`](lean/Collatz/Barrier/Crossing.lean#L21) · [`Collatz.Barrier.first_crossing`](lean/Collatz/Barrier/Crossing.lean#L38) · [`Collatz.Barrier.uniform_atom`](lean/Collatz/Barrier/Atom.lean#L50) · [`Collatz.Barrier.candidate_of_crossing`](lean/Collatz/Barrier/Candidate.lean#L39)

<a id="r4-8"></a>

### Lemma 4.8 · Real crossing on the grid

[`lem:realgrid`](paper/main.tex#L1115) · [Audit](lean/Audit/Statements.lean#L278) · **Internal**

These are pathwise identities on the divisible branch. The crossing event, lifted trajectory and the time available for marks are proved separately.

[`Collatz.RealGrid.Lift.formula`](lean/Collatz/RealGrid/Ratio.lean#L23) · [`Collatz.RealGrid.Lift.away`](lean/Collatz/RealGrid/Coordinates.lean#L42) · [`Collatz.RealGrid.Exit.nonzero`](lean/Collatz/RealGrid/Visible.lean#L56) · [`Collatz.RealGrid.Exit.above`](lean/Collatz/RealGrid/Visible.lean#L52) · [`Collatz.RealGrid.Exit.below`](lean/Collatz/RealGrid/Visible.lean#L62) · [`Collatz.RealGrid.Exit.event`](lean/Collatz/RealGrid/Past.lean#L38) · [`Collatz.RealGrid.Exit.overshoot`](lean/Collatz/RealGrid/First.lean#L25) · [`Collatz.RealGrid.Exit.later`](lean/Collatz/RealGrid/First.lean#L42) · [`Collatz.RealGrid.Exit.covers`](lean/Collatz/RealGrid/RealEvent.lean#L32) · [`Collatz.RealGrid.Exit.color`](lean/Collatz/RealGrid/RealEvent.lean#L36)

<a id="r4-9"></a>

### Lemma 4.9 · A finite cover from rounded multiples

[`lem:marked`](paper/main.tex#L1137) · [Audit](lean/Audit/Statements.lean#L300) · **Internal**

Short codes label the small-white set. Equal codes give the diameter bound for arbitrary real inputs. The last theorem gives the weighted version on a finite set of candidates.

[`Collatz.RealMarks.slip_bound`](lean/Collatz/RealMarks/Rounding.lean#L40) · [`Collatz.RealMarks.slip_free`](lean/Collatz/RealMarks/Rounding.lean#L46) · [`Collatz.RealMarks.mass`](lean/Collatz/RealMarks/Book.lean#L26) · [`Collatz.RealMarks.short_bound`](lean/Collatz/RealMarks/Book.lean#L37) · [`Collatz.RealMarks.Schedule.in_short`](lean/Collatz/RealMarks/Cheap.lean#L20) · [`Collatz.RealMarks.Schedule.recover`](lean/Collatz/RealMarks/Reading.lean#L29) · [`Collatz.RealMarks.Schedule.close`](lean/Collatz/RealMarks/Reading.lean#L39) · [`Collatz.RealMarks.Schedule.cover`](lean/Collatz/RealMarks/Cheap.lean#L25)

<a id="r4-10"></a>

### Lemma 4.10 · Mass of the marked candidates

[`lem:markedmass`](paper/main.tex#L1168) · [Audit](lean/Audit/Statements.lean#L318) · **Weak logarithm bound from BLS**

The marked points in one short interval have separated times. The input is the weaker two-logarithm estimate. The sum is over first-crossing masses. The unconditional equivalence `bls_threshold` permits the inclusive threshold in the published statement. The lower bound itself is external.

[`Collatz.MarkSpacing.Good.amp_distance`](lean/Collatz/MarkSpacing/Distance.lean#L35) · [`Collatz.MarkSpacing.Good.separation`](lean/Collatz/MarkSpacing/Spacing.lean#L23) · [`Collatz.MarkSpacing.Good.span`](lean/Collatz/MarkSpacing/Drift.lean#L46) · [`Collatz.MarkSpacing.interval_count`](lean/Collatz/MarkSpacing/Span.lean#L22) · [`Collatz.MarkSpacing.interval_mass`](lean/Collatz/MarkSpacing/Diameter.lean#L21) · [`Collatz.MarkSpacing.atom`](lean/Collatz/MarkSpacing/Price.lean#L48) · [`Collatz.MarkSpacing.estimate`](lean/Collatz/MarkSpacing/Cost.lean#L26) · [`Collatz.Separation.External.bls_threshold`](lean/Collatz/ExternalForms.lean#L23)

<a id="r4-11"></a>

### Proposition 4.11 · The real branch

[`prop:real`](paper/main.tex#L1193) · [Audit](lean/Audit/Statements.lean#L336) · **Weak logarithm bound from BLS**

The actual crossing is covered by a prefix event and a test of the following pairs. `entry_mean` factors at each deterministic cut. `one_future` bounds the candidate sum at a common fixed suffix and `total_mean` averages this bound. Neither step conditions on the final radius.

[`Collatz.RealWindow.independent`](lean/Collatz/RealWindow/Probability.lean#L29) · [`Collatz.RealWindow.hit_sum`](lean/Collatz/RealWindow/Terms.lean#L45) · [`Collatz.RealWindow.total_mean`](lean/Collatz/RealWindow/Suffix.lean#L27) · [`Collatz.RealDecay.shock_mean`](lean/Collatz/RealDecay/Error.lean#L33) · [`Collatz.RealDecay.real_estimate`](lean/Collatz/RealDecay/Event.lean#L22) · [`Collatz.RealDecay.majorize`](lean/Collatz/RealDecay/Envelope.lean#L42) · [`Collatz.RealDecay.realCut`](lean/Collatz/RealDecay/Exponential.lean#L20) · [`Collatz.RealDecay.covered`](lean/Collatz/RealDecay/Envelope.lean#L22) · [`Collatz.RealWindow.entry_mean`](lean/Collatz/RealWindow/Crossings.lean#L44) · [`Collatz.RealWindow.one_future`](lean/Collatz/RealWindow/Partition.lean#L23)

<a id="r4-12"></a>

### Corollary 4.12 · Compact costs on the right

[`cor:compact`](paper/main.tex#L1253) · [Audit](lean/Audit/Statements.lean#L358) · **Weak logarithm bound from BLS**

The local result uses the weak bound by combining the two exits and 3.3. The specialization `records` takes BLS and returns the compact input needed in Section 6.

[`Collatz.BinaryExit.observation`](lean/Collatz/BinaryExit/RealCut.lean#L34) · [`Collatz.RealDecay.realCut`](lean/Collatz/RealDecay/Exponential.lean#L20) · [`Collatz.RealDecay.first_observation`](lean/Collatz/RealDecay/Exponential.lean#L38) · [`Collatz.RealDecay.records`](lean/Collatz/RealDecay/Exponential.lean#L42) · [`Collatz.MarkSpacing.from_bls`](lean/Collatz/MarkSpacing/Dilation.lean#L24) · [`Collatz.Watch.single`](lean/Collatz/Watch/Compact.lean#L22)

## 5. The sparse grid

<a id="r5-1"></a>

### Lemma 5.1 · A common exit numerator

[`lem:neighbor`](paper/main.tex#L1305) · [Audit](lean/Audit/Statements.lean#L372) · **Internal**

The good-neighbour statement and the exceptional count are distinct. The latter uses a common numerator, so the digit estimate applies on one fixed interval of entering totals.

[`Collatz.SparseBlocks.Dark.constant`](lean/Collatz/SparseBlocks/Window.lean#L47) · [`Collatz.SparseBlocks.Trigger.neighbor`](lean/Collatz/SparseBlocks/Agree.lean#L33) · [`Collatz.SparseBlocks.Trigger.same_time`](lean/Collatz/SparseBlocks/Agree.lean#L41) · [`Collatz.SparseBlocks.common_num`](lean/Collatz/SparseBlocks/Numerator.lean#L24) · [`Collatz.SparseBlocks.neighbors`](lean/Collatz/SparseBlocks/Transfer.lean#L42) · [`Collatz.SparseBlocks.local_count`](lean/Collatz/SparseBlocks/Future.lean#L24)

<a id="r5-2"></a>

### Lemma 5.2 · Comparison of totals

[`lem:change`](paper/main.tex#L1349) · [Audit](lean/Audit/Statements.lean#L386) · **Internal**

The comparison matrix controls row and column masses in opposite directions. The exponential conclusion is uniform in the fixed future.

[`Collatz.NearbyTotals.Room.neighbors`](lean/Collatz/NearbyTotals/Backward.lean#L37) · [`Collatz.NearbyTotals.rows`](lean/Collatz/NearbyTotals/Neighbors.lean#L25) · [`Collatz.NearbyTotals.columns`](lean/Collatz/NearbyTotals/Neighbors.lean#L37) · [`Collatz.NearbyTotals.compare`](lean/Collatz/NearbyTotals/Matrix.lean#L25) · [`Collatz.NearbyTotals.probability`](lean/Collatz/NearbyTotals/Transfer.lean#L31) · [`Collatz.NearbyTotals.moment`](lean/Collatz/NearbyTotals/Bias.lean#L28)

<a id="r5-3"></a>

### Lemma 5.3 · A sliding count

[`lem:sliding`](paper/main.tex#L1401) · [Audit](lean/Audit/Statements.lean#L400) · **Internal**

The choices for each white point have cardinality $l$. `Rare.fits` checks the end of the test window. The black past makes the sets of choices disjoint. In `cover`, all discarded choices lie in a single range of size $B$, called `smooth` in Lean. The final moment bound allows a larger bias range.

[`Collatz.Sliding.Rare.card`](lean/Collatz/Sliding/Count.lean#L49) · [`Collatz.Sliding.geometric_price`](lean/Collatz/Sliding/Geometric.lean#L32) · [`Collatz.Sliding.weight_sum`](lean/Collatz/Sliding/Geometric.lean#L47) · [`Collatz.Sliding.packing`](lean/Collatz/Sliding/Packing.lean#L40) · [`Collatz.Sliding.aggregate`](lean/Collatz/Sliding/Price.lean#L35) · [`Collatz.Sliding.moment`](lean/Collatz/Sliding/Starts.lean#L51) · [`Collatz.Sliding.estimate`](lean/Collatz/Sliding/Merge.lean#L41) · [`Collatz.Sliding.Rare.far`](lean/Collatz/Sliding/Count.lean#L42) · [`Collatz.Sliding.Rare.fits`](lean/Collatz/Sliding/Transfer.lean#L25) · [`Collatz.Sliding.disjoint`](lean/Collatz/Sliding/Packing.lean#L25) · [`Collatz.Sliding.cover`](lean/Collatz/Sliding/Packing.lean#L47)

<a id="r5-4"></a>

### Lemma 5.4 · A renewal estimate

[`lem:longcost`](paper/main.tex#L1458) · [Audit](lean/Audit/Statements.lean#L424) · **Internal**

The cost split charges the unfinished black run to the prefix. `penalty_restart` proves $F+Q'\le Q$ with the same scale cutoff $M$ in both terms. The credit and the entering grid are known at the cut. `conditional` uses the bound on the suffix before induction over the remaining target length.

[`Collatz.Opening.cost_split`](lean/Collatz/Opening/Balance.lean#L39) · [`Collatz.Opening.first_price`](lean/Collatz/Opening/Balance.lean#L52) · [`Collatz.Opening.reduction`](lean/Collatz/Opening/Discount.lean#L29) · [`Collatz.Opening.real_mean`](lean/Collatz/Opening/RealTilt.lean#L59) · [`Collatz.Opening.binary_mean`](lean/Collatz/Opening/Intermediate.lean#L39) · [`Collatz.Opening.start_bound`](lean/Collatz/Opening/Reduction.lean#L38) · [`Collatz.Opening.iterate`](lean/Collatz/Opening/Iteration.lean#L49) · [`Collatz.Opening.renewal`](lean/Collatz/Opening/Reduction.lean#L48) · [`Collatz.Opening.credit_paid`](lean/Collatz/Opening/Tail.lean#L26) · [`Collatz.Opening.penalty_restart`](lean/Collatz/Opening/Tail.lean#L43) · [`Collatz.Opening.conditional`](lean/Collatz/Opening/Iteration.lean#L33)

<a id="r5-5"></a>

### Proposition 5.5 · The sparse grid estimate

[`prop:sparsegrid`](paper/main.tex#L1548) · [Audit](lean/Audit/Statements.lean#L448) · **Internal**

The two exponentials are combined with nonnegative weights summing to at most one. The final specialization packages the sparse input for Section 6.

[`Collatz.SparseMoment.joint`](lean/Collatz/SparseMoment/Weights.lean#L53) · [`Collatz.SparseMoment.compare`](lean/Collatz/SparseMoment/Comparison.lean#L26) · [`Collatz.SparseMoment.blend`](lean/Collatz/SparseMoment/Comparison.lean#L35) · [`Collatz.SparseMoment.raw_le`](lean/Collatz/SparseMoment/Estimate.lean#L30) · [`Collatz.SparseMoment.estimate`](lean/Collatz/SparseMoment/Estimate.lean#L40) · [`Collatz.SparseMoment.sparse`](lean/Collatz/SparseMoment/Discount.lean#L35)

## 6. Summing on one word

<a id="r6-1"></a>

### Lemma 6.1 · Finite frequency separation

[`lem:finitesep`](paper/main.tex#L1601) · [Audit](lean/Audit/Statements.lean#L462) · **S23**

The first separation alternative uses integer divisibility alone. The second invokes the finite-line statement. The last eight links verify its translation. They use the full prime parts in one direction and arbitrary dividing powers in the other. Only the equivalence is internal. In the grid lemmas the separating segment is reindexed to start at zero.

[`Collatz.Subspace.Grid.Same.certificate`](lean/Collatz/Subspace/Frequencies.lean#L63) · [`Collatz.Subspace.Grid.sparse`](lean/Collatz/Subspace/Frequencies.lean#L74) · [`Collatz.Subspace.small_product`](lean/Collatz/Subspace/Bound.lean#L39) · [`Collatz.Subspace.uniform`](lean/Collatz/Subspace/Lines.lean#L72) · [`Collatz.Subspace.frequency_separation`](lean/Collatz/Subspace/Frequencies.lean#L90) · [`Collatz.Subspace.frequency_scale`](lean/Collatz/Subspace/Frequencies.lean#L104) · [`Collatz.Subspace.External.placeProduct`](lean/Collatz/ExternalForms.lean#L42) · [`Collatz.Subspace.External.primeParts`](lean/Collatz/ExternalForms.lean#L48) · [`Collatz.Subspace.External.norm_of_integer`](lean/Collatz/ExternalForms.lean#L51) · [`Collatz.Subspace.External.product_eq`](lean/Collatz/ExternalForms.lean#L58) · [`Collatz.Subspace.External.power_test`](lean/Collatz/ExternalForms.lean#L66) · [`Collatz.Subspace.External.places_iff`](lean/Collatz/ExternalForms.lean#L73) · [`Collatz.Subspace.External.parts_bound`](lean/Collatz/ExternalForms.lean#L83) · [`Collatz.Subspace.External.schlickewei23_product`](lean/Collatz/ExternalForms.lean#L97)

<a id="r6-2"></a>

### Lemma 6.2 · Separation

[`lem:separate`](paper/main.tex#L1663) · [Audit](lean/Audit/Statements.lean#L492) · **S23**

Only the compact bounded-height case needs S23. The unbounded case uses the faster growth of the inverse modulus.

[`Collatz.Subspace.scale_lower`](lean/Collatz/Subspace/Width.lean#L46) · [`Collatz.Subspace.scale_height`](lean/Collatz/Subspace/Height.lean#L31) · [`Collatz.Subspace.height_power`](lean/Collatz/Subspace/Separation.lean#L39) · [`Collatz.Subspace.linear_compact`](lean/Collatz/Subspace/Scaled.lean#L20) · [`Collatz.Subspace.linear_sparse`](lean/Collatz/Subspace/Separation.lean#L26)

<a id="r6-3"></a>

### Lemma 6.3 · Predictable pairs

[`lem:predict`](paper/main.tex#L1689) · [Audit](lean/Audit/Statements.lean#L504) · **Internal**

For an arbitrary predictable decision, `predictable_pairs` gives both inequalities with the cost $J$ of the paper. It applies `tilted_mean` to $2J$. The grid-specific `Exchange.weighted` retains the admissibility indicator used in 6.7.

[`Collatz.Conditioning.Predictable.estimate`](lean/Collatz/Conditioning/Predict.lean#L62) · [`Collatz.Conditioning.gate_le`](lean/Collatz/Conditioning/Weighted.lean#L20) · [`Collatz.Conditioning.tilted_mean`](lean/Collatz/Conditioning/Weighted.lean#L44) · [`Collatz.Exchange.predictable`](lean/Collatz/Exchange/Predictable.lean#L49) · [`Collatz.Exchange.weighted`](lean/Collatz/Exchange/Tilt.lean#L47) · [`Collatz.Conditioning.predictable_pairs`](lean/Collatz/Conditioning/Weighted.lean#L64)

<a id="r6-4"></a>

### Lemma 6.4 · Two moment inequalities

[`lem:holder`](paper/main.tex#L1709) · [Audit](lean/Audit/Statements.lean#L518) · **Internal**

The weighted inequality keeps the factor f on the right. The finite-law version allows a real exponent and the version used in the segment proof uses the integral order.

[`Collatz.Moment.power_mean`](lean/Collatz/Moment/Jensen.lean#L21) · [`Collatz.Moment.retained`](lean/Collatz/Moment/Retained.lean#L21) · [`Collatz.Moment.frequency_product`](lean/Collatz/Moment/Frequency.lean#L35) · [`Collatz.Exchange.penalty`](lean/Collatz/Exchange/Power.lean#L23)

<a id="r6-5"></a>

### Lemma 6.5 · Short records

[`lem:short`](paper/main.tex#L1729) · [Audit](lean/Audit/Statements.lean#L528) · **Internal**

The disjoint-block cost bound and the decoding estimate are separate. The many-block inequality gives the last display. Its application to the sparse grid is included.

[`Collatz.RunCost.restart`](lean/Collatz/RunCost/Restart.lean#L30) · [`Collatz.RunCost.budget`](lean/Collatz/RunCost/Restart.lean#L44) · [`Collatz.RunCost.record_sum`](lean/Collatz/RunCost/Sum.lean#L52) · [`Collatz.RunCost.block`](lean/Collatz/RunCost/Interval.lean#L39) · [`Collatz.RunCost.short_record`](lean/Collatz/RunCost/Elementary.lean#L30) · [`Collatz.RunCost.shifted_record`](lean/Collatz/RunCost/Elementary.lean#L37) · [`Collatz.Moment.many_blocks`](lean/Collatz/Moment/Short.lean#L21) · [`Collatz.Exchange.sparse_sum`](lean/Collatz/Exchange/SparseMoment.lean#L30)

<a id="r6-6"></a>

### Lemma 6.6 · A maximum over entering counts

[`lem:aggregate`](paper/main.tex#L1831) · [Audit](lean/Audit/Statements.lean#L546) · **Internal**

The comparison with the product uses good prefixes pointwise. `remove_last` and `iterate` integrate the local weights in reverse order under independent letters. `envelope_moment` pays $s+1$ after taking the power. The mode bound `mean_mass` and one conditioning on the entire free count cost at most $4s$, uniformly in $S$.

[`Collatz.Exchange.alerts_mean`](lean/Collatz/Exchange/Alerts.lean#L48) · [`Collatz.Exchange.envelope_attained`](lean/Collatz/Exchange/Envelope.lean#L39) · [`Collatz.Exchange.envelope_moment`](lean/Collatz/Exchange/Counts.lean#L23) · [`Collatz.Exchange.many_segments`](lean/Collatz/Exchange/Counts.lean#L39) · [`Collatz.Exchange.compare_row`](lean/Collatz/Exchange/Product.lean#L21) · [`Collatz.Exchange.aggregate`](lean/Collatz/Exchange/Product.lean#L48) · [`Collatz.Exchange.positive_bound`](lean/Collatz/Exchange/Segment.lean#L40) · [`Collatz.Exchange.remove_last`](lean/Collatz/Exchange/Iteration.lean#L29) · [`Collatz.Exchange.iterate`](lean/Collatz/Exchange/Iteration.lean#L52) · [`Collatz.Conditioning.conditional`](lean/Collatz/Conditioning/Condition.lean#L23) · [`Collatz.Conditioning.at_mean`](lean/Collatz/Conditioning/Mode.lean#L35) · [`Collatz.Opportunities.mean_mass`](lean/Collatz/Opportunities/Mean.lean#L44)

<a id="r6-7"></a>

### Proposition 6.7 · From local costs to a linear band

[`prop:exchange`](paper/main.tex#L1891) · [Audit](lean/Audit/Statements.lean#L572) · **S23 and two internal estimates**

The reduction takes `Compact`, `Sparse` and S23. The proof of `band` supplies both local bounds, using BLS on the compact branch. For sparse blocks, `copies_fit` uses $L\le65\theta D$ and $\theta q\le1/250$. The records are compared word by word. Their separation uses the elementary first clause of 6.1.

[`Collatz.Exchange.compact_sum`](lean/Collatz/Exchange/CompactRecords.lean#L29) · [`Collatz.Exchange.compact_moment`](lean/Collatz/Exchange/CompactRecords.lean#L45) · [`Collatz.Exchange.sparse_sum`](lean/Collatz/Exchange/SparseMoment.lean#L30) · [`Collatz.Exchange.sparse_moment`](lean/Collatz/Exchange/SparseMoment.lean#L64) · [`Collatz.Exchange.segment_moments`](lean/Collatz/Exchange/Local.lean#L23) · [`Collatz.Exchange.rows`](lean/Collatz/Exchange/Rows.lean#L27) · [`Collatz.Exchange.exchange`](lean/Collatz/Exchange/Band.lean#L45) · [`Collatz.SparseMoment.band`](lean/Collatz/SparseMoment/Main.lean#L26) · [`Collatz.Exchange.copies_lower`](lean/Collatz/Exchange/SparseLengths.lean#L27) · [`Collatz.Exchange.copies_upper`](lean/Collatz/Exchange/SparseLengths.lean#L33) · [`Collatz.Exchange.length_upper`](lean/Collatz/Exchange/SparseLengths.lean#L42) · [`Collatz.Exchange.copies_fit`](lean/Collatz/Exchange/SparseLengths.lean#L46) · [`Collatz.Exchange.length_cost`](lean/Collatz/Exchange/SparseLengths.lean#L61)

<a id="r6-8"></a>

### Proposition 6.8 · One matching for linear initial exponents

[`prop:blocks`](paper/main.tex#L2001) · [Audit](lean/Audit/Main.lean#L56) · **S23 and BLS**

A single family of free pairs precedes both shift quantifiers and works for all tested frequencies. The length variable is the full block length. The shift bound and the frequency width are different parameters.

[`Collatz.Exchange.LargeShifts.separation`](lean/Collatz/Exchange/LargeShifts.lean#L36) · [`Collatz.Exchange.LargeShifts.moment`](lean/Collatz/Exchange/LargeShifts.lean#L71) · [`Collatz.Exchange.LargeShifts.rows`](lean/Collatz/Exchange/LargeShifts.lean#L96) · [`Collatz.Exchange.LargeShifts.uniform`](lean/Collatz/Exchange/LargeShifts.lean#L148) · [`Collatz.Matching.DisjointPairs`](lean/Collatz/Matching/Turn.lean#L68) · [`Collatz.Matching.positive`](lean/Collatz/Matching/Positive.lean#L19)

<a id="r6-9"></a>

### Corollary 6.9 · Conditional Fourier sums and translated intervals

[`cor:conditional`](paper/main.tex#L2037) · [Audit](lean/Audit/Main.lean#L70) · **S23 and BLS**

The matching precedes the shifts. For fixed shifts and observation, one error per fibre controls both the near Fourier sum and rotated intervals. `restrict_stable` extends an observation by `none` off the sample. `Windows.on_support` extends the tested coordinate by $Y$ off the fibre. `exceptional_mass` bounds the mass of errors above $d^{-A/2}$ by $C d^{-A/2}$, with no pointwise guarantee on the discarded fibres.

[`Collatz.Matching.Fibres.restrict_stable`](lean/Collatz/Matching/Weights.lean#L27) · [`Collatz.Matching.Fibres.conditional_band`](lean/Collatz/Matching/Fibres.lean#L94) · [`Collatz.Matching.Fibres.weighted`](lean/Collatz/Matching/Weights.lean#L37) · [`Collatz.Matching.Fibres.weighted_relative`](lean/Collatz/Matching/Weights.lean#L56) · [`Collatz.Fourier.Sample.move_error`](lean/Collatz/Fourier/Perturb.lean#L55) · [`Collatz.Exchange.BlockLaw.left_near`](lean/Collatz/Exchange/BlockLaw.lean#L37) · [`Collatz.Exchange.BlockLaw.right_near`](lean/Collatz/Exchange/BlockLaw.lean#L32) · [`Collatz.Exchange.BlockLaw.conditional_windows`](lean/Collatz/Exchange/BlockLaw.lean#L106) · [`Collatz.Exchange.BlockLaw.near_band`](lean/Collatz/Exchange/Coordinates.lean#L41) · [`Collatz.Exchange.BlockLaw.conditional_coordinates`](lean/Collatz/Exchange/Coordinates.lean#L52) · [`Collatz.Matching.Fibres.Stable`](lean/Collatz/Matching/Fibres.lean#L24) · [`Collatz.Exchange.BlockLaw.Windows`](lean/Collatz/Exchange/BlockLaw.lean#L49) · [`Collatz.Exchange.BlockLaw.Windows.on_support`](lean/Collatz/Exchange/FibreBounds.lean#L25) · [`Collatz.Exchange.BlockLaw.exceptional_mass`](lean/Collatz/Exchange/FibreBounds.lean#L48)

<a id="r6-10"></a>

### Corollary 6.10 · A block with a free first letter

[`cor:freeblock`](paper/main.tex#L2109) · [Audit](lean/Audit/Main.lean#L100) · **S23 and BLS**

Padding inserts a one before the entire word, including words beginning with zero. The bijection numbers the original positions from 1 to $d$ and keeps the inserted one outside the matching. The local schedule deletes this extra bit. The map $k\mapsto 3k$ changes each coefficient by a constant phase and preserves its modulus. The control on the fibre includes both $X$ and $Y$.

[`Collatz.Exchange.FreeWord.blocks`](lean/Collatz/Exchange/FreeWord.lean#L24) · [`Collatz.Exchange.FreeWord.padding`](lean/Collatz/Exchange/FreeWord.lean#L43) · [`Collatz.Exchange.FreeWord.local_bits`](lean/Collatz/Exchange/FreeWord.lean#L75) · [`Collatz.Exchange.FreeWord.local_end`](lean/Collatz/Exchange/FreeWord.lean#L93) · [`Collatz.Exchange.FreeWord.numerator`](lean/Collatz/Exchange/FreeWord.lean#L98) · [`Collatz.Exchange.FreeWord.triple`](lean/Collatz/Exchange/FreeWord.lean#L135) · [`Collatz.Fourier.Sample.triple_transform`](lean/Collatz/Fourier/Triple.lean#L22) · [`Collatz.Fourier.Sample.triple_error`](lean/Collatz/Fourier/Triple.lean#L33) · [`Collatz.Exchange.FreeWord.target_near`](lean/Collatz/Exchange/FreeBlock.lean#L37) · [`Collatz.Exchange.FreeWord.Controls`](lean/Collatz/Exchange/FreeBlock.lean#L27) · [`Collatz.Exchange.FreeWord.conditional_free`](lean/Collatz/Exchange/FreeBlock.lean#L96)

## 7. Raw characters

<a id="r7-1"></a>

### Lemma 7.1 · Exchange of two adjacent letters

[`lem:swap`](paper/main.tex#L2155) · [Audit](lean/Audit/Statements.lean#L600) · **Internal**

Unreduced changes are integer identities with the old and new suffix lengths differing by one. They do not depend on other orientations.

[`Collatz.Rees.W_balanced`](lean/Collatz/Rees/Exchange.lean#L30) · [`Collatz.Rees.Z_balanced`](lean/Collatz/Rees/Exchange.lean#L53) · [`Collatz.Rees.exchange_unit`](lean/Collatz/Rees/Exchange.lean#L44) · [`Collatz.Rees.Schedule.Swap.change_W`](lean/Collatz/Rees/Swap.lean#L82) · [`Collatz.Rees.Schedule.Swap.change_Z`](lean/Collatz/Rees/Swap.lean#L72) · [`Collatz.Rees.Schedule.Swap.bound_W`](lean/Collatz/Rees/Swap.lean#L98) · [`Collatz.Rees.Schedule.Swap.bound_Z`](lean/Collatz/Rees/Swap.lean#L92) · [`Collatz.Rees.Schedule.Swap.independent`](lean/Collatz/Rees/Swap.lean#L104)

<a id="r7-2"></a>

### Lemma 7.2 · Transferring the absolute sum

[`lem:large`](paper/main.tex#L2198) · [Audit](lean/Audit/Statements.lean#L618) · **Internal**

Large orders are charged to nonzero frequencies with bounded multiplicity. The count and contribution of the other characters are separate finite results.

[`Collatz.Matching.formulaRaw`](lean/Collatz/Matching/Raw.lean#L23) · [`Collatz.Matching.raw_large`](lean/Collatz/Matching/Pairing.lean#L50) · [`Collatz.Matching.freq_inj`](lean/Collatz/Matching/Rectangle.lean#L27) · [`Collatz.Matching.choose_multiple`](lean/Collatz/Matching/Multiple.lean#L26) · [`Collatz.Matching.multiplicity`](lean/Collatz/Matching/Multiplicity.lean#L20) · [`Collatz.Matching.large_sum`](lean/Collatz/Matching/Large.lean#L23) · [`Collatz.Matching.brief_count`](lean/Collatz/Matching/Small.lean#L30) · [`Collatz.Matching.brief_sum`](lean/Collatz/Matching/Small.lean#L19) · [`Collatz.Matching.raw_sum`](lean/Collatz/Matching/Merge.lean#L22)

<a id="r7-3"></a>

### Lemma 7.3 · Finding an odd representative

[`lem:opportunity`](paper/main.tex#L2253) · [Audit](lean/Audit/Statements.lean#L638) · **Internal**

A unit can be reached with at most 27 extra steps. The proof then pads to length 30 and records how many ones are required.

[`Collatz.Rees.right_step`](lean/Collatz/Rees/RightStep.lean#L20) · [`Collatz.Rees.even_step`](lean/Collatz/Rees/RightStep.lean#L55) · [`Collatz.Rees.odd_step_unit`](lean/Collatz/Rees/RightStep.lean#L96) · [`Collatz.Rees.even_fork`](lean/Collatz/Rees/RightStep.lean#L109) · [`Collatz.Rees.opportunity`](lean/Collatz/Rees/Opportunity.lean#L37) · [`Collatz.Opportunities.extend_trial`](lean/Collatz/Opportunities/Pattern.lean#L67) · [`Collatz.Opportunities.sparse_trial`](lean/Collatz/Opportunities/Pattern.lean#L75) · [`Collatz.Opportunities.compact_trial`](lean/Collatz/Opportunities/Pattern.lean#L80)

<a id="r7-4"></a>

### Lemma 7.4 · An auxiliary matching

[`lem:mask`](paper/main.tex#L2290) · [Audit](lean/Audit/Statements.lean#L656) · **Internal**

The orientation estimate holds for each fixed mask. The auxiliary average uses independence of the mask and the letters. The subsequent length-30 construction in 7.5 bounds the probability of a success for this law.

[`Collatz.Matching.brief_success`](lean/Collatz/Matching/Bounded.lean#L43) · [`Collatz.Matching.brief_match`](lean/Collatz/Matching/Bounded.lean#L53) · [`Collatz.Matching.selected_pairs`](lean/Collatz/Matching/Auxiliary.lean#L23) · [`Collatz.Matching.brief_auxiliary`](lean/Collatz/Matching/Auxiliary.lean#L34) · [`Collatz.Opportunities.masked`](lean/Collatz/Opportunities/Comparison.lean#L50)

<a id="r7-5"></a>

### Lemma 7.5 · A comparison with frequency one

[`lem:tilt`](paper/main.tex#L2309) · [Audit](lean/Audit/Statements.lean#L668) · **Internal**

After rank exhaustion the two representatives vanish and no success is counted. The compact trial and the sparse one with just one occurrence of 1 are witnesses for independent letter and mask draws. `drift_even` controls the other sparse case. `Local.class_bound` works backwards within an offset class, `Local.windows` combines classes by convexity, and `uniform_compare` conditions on the total. The final comparison is valid for any deterministic matching.

[`Collatz.Opportunities.choose_budget`](lean/Collatz/Opportunities/Constants.lean#L37) · [`Collatz.Opportunities.Budget.local_bound`](lean/Collatz/Opportunities/Contraction.lean#L59) · [`Collatz.Opportunities.Budget.all_starts`](lean/Collatz/Opportunities/Global.lean#L51) · [`Collatz.Opportunities.Budget.charge`](lean/Collatz/Opportunities/Averaging.lean#L31) · [`Collatz.Opportunities.Budget.tilt`](lean/Collatz/Opportunities/Averaging.lean#L42) · [`Collatz.Opportunities.Budget.bounded_order`](lean/Collatz/Opportunities/Single.lean#L21) · [`Collatz.Opportunities.Budget.one`](lean/Collatz/Opportunities/Single.lean#L57) · [`Collatz.Opportunities.mark_comparison`](lean/Collatz/Opportunities/Totals.lean#L60) · [`Collatz.Opportunities.young_mean`](lean/Collatz/Opportunities/Averaging.lean#L69) · [`Collatz.Opportunities.zero_rank`](lean/Collatz/Opportunities/ZeroRank.lean#L20) · [`Collatz.Opportunities.no_mark_zero`](lean/Collatz/Opportunities/ZeroRank.lean#L29) · [`Collatz.Opportunities.compact_trial`](lean/Collatz/Opportunities/Pattern.lean#L80) · [`Collatz.Opportunities.compact_win`](lean/Collatz/Opportunities/Witness.lean#L53) · [`Collatz.Opportunities.sparse_trial`](lean/Collatz/Opportunities/Pattern.lean#L75) · [`Collatz.Opportunities.sparse_win`](lean/Collatz/Opportunities/Witness.lean#L45) · [`Collatz.Opportunities.drift_even`](lean/Collatz/Opportunities/Increment.lean#L53) · [`Collatz.Opportunities.Local.class_bound`](lean/Collatz/Opportunities/Spaced.lean#L41) · [`Collatz.Opportunities.Local.windows`](lean/Collatz/Opportunities/Convexity.lean#L36) · [`Collatz.Opportunities.uniform_compare`](lean/Collatz/Opportunities/Mean.lean#L51) · [`Collatz.Opportunities.count_small`](lean/Collatz/Opportunities/Counting.lean#L34) · [`Collatz.Opportunities.count_end`](lean/Collatz/Opportunities/Counting.lean#L49)

<a id="r7-6"></a>

### Lemma 7.6 · Bounded orders

[`lem:small`](paper/main.tex#L2436) · [Audit](lean/Audit/Statements.lean#L712) · **Reduction**

The positive estimate is used at frequency one on the circle with zero initial shifts. The balancing argument uses exponent $2A+1$ and threshold $s^{A+1}$. It requires no raw residue estimate.

[`Collatz.Opportunities.frequency_one`](lean/Collatz/Opportunities/Decay.lean#L25) · [`Collatz.Opportunities.balance`](lean/Collatz/Opportunities/Decay.lean#L40) · [`Collatz.Opportunities.from_exchange`](lean/Collatz/Opportunities/Decay.lean#L49) · [`Collatz.Precision.BriefEstimate`](lean/Collatz/Precision/Inputs.lean#L58)

<a id="r7-7"></a>

### Lemma 7.7 · Product inversion

[`lem:inversion`](paper/main.tex#L2449) · [Audit](lean/Audit/Statements.lean#L722) · **Internal**

Finite orthogonality on the product group yields an absolute bound on the normalized mass error. No independence of the two coordinates is assumed.

[`Collatz.Fourier.inversion`](lean/Collatz/Fourier/Inversion.lean#L29) · [`Collatz.Fourier.pair_inversion`](lean/Collatz/Fourier/Product.lean#L18) · [`Collatz.Fourier.Sample.mass_identity`](lean/Collatz/Fourier/Coefficients.lean#L27) · [`Collatz.Fourier.Sample.product_error`](lean/Collatz/Fourier/Coefficients.lean#L41) · [`Collatz.Rees.raw_bound`](lean/Collatz/Rees/RawBound.lean#L25)

## 8. Mixtures and applications

<a id="r8-1"></a>

### Lemma 8.1 · Mixing over total times

[`lem:mixlaw`](paper/main.tex#L2473) · [Audit](lean/Audit/Statements.lean#L734) · **Internal**

A vector records failures before each success. Regrouping its product law proves agreement with the mixture definition. The error bounds cover probabilities, one-sided tests and the sum over raw characters.

[`Collatz.GapLaw.generating`](lean/Collatz/GapLaw/Mass.lean#L35) · [`Collatz.GapLaw.normalized`](lean/Collatz/GapLaw/Mass.lean#L50) · [`Collatz.GapLaw.regroup`](lean/Collatz/GapLaw/Average.lean#L43) · [`Collatz.GapLaw.geometric_prob`](lean/Collatz/GapLaw/Average.lean#L64) · [`Collatz.GapLaw.lower_tail`](lean/Collatz/GapLaw/Lower.lean#L51) · [`Collatz.GapLaw.absorbed`](lean/Collatz/GapLaw/Width.lean#L65) · [`Collatz.GapLaw.relative`](lean/Collatz/GapLaw/Error.lean#L32) · [`Collatz.GapLaw.upper`](lean/Collatz/GapLaw/Error.lean#L47) · [`Collatz.GapLaw.sigma_bound`](lean/Collatz/GapLaw/Complex.lean#L57) · [`Collatz.GapLaw.by_total`](lean/Collatz/GapLaw/Average.lean#L33)

<a id="r8-2"></a>

### Corollary 8.2 · The two push-forward bounds

[`cor:rees`](paper/main.tex#L2526) · [Audit](lean/Audit/Main.lean#L124) · **S23 and BLS**

The first declaration gives one width for both laws and all positive lengths. `rees_one` also gives a width independent of the digit tolerance. `Geometric.push_forwards` spells out both product-weighted sums, including $p=0$ and every tolerance at least $c>0$. The suffix offsets and the signed digit sum agree with the schedule definitions. `rees_criterion` gives the absolute sum at $h=0$. The finite carry argument giving $(1+c_1)(s+1)$ and hence $4s$ uses neither external theorem. The stronger factor 4 uses the endpoint law.

[`Collatz.SparseMoment.rees`](lean/Collatz/SparseMoment/Main.lean#L34) · [`Collatz.Precision.Conclusions.rees_one`](lean/Collatz/Precision/Conclusions.lean#L70) · [`Collatz.Precision.Conclusions.rees_four_one`](lean/Collatz/Precision/Conclusions.lean#L77) · [`Collatz.Rees.Schedule.digit_residue`](lean/Collatz/Rees/Raw.lean#L68) · [`Collatz.Precision.Geometric.suffix_eq`](lean/Collatz/Precision/Geometric.lean#L46) · [`Collatz.Precision.Geometric.digitSum_eq`](lean/Collatz/Precision/Geometric.lean#L58) · [`Collatz.Precision.Geometric.push_forwards`](lean/Collatz/Precision/Geometric.lean#L68) · [`Collatz.Precision.Conclusions.rees_criterion`](lean/Collatz/Precision/CommonWidth.lean#L121) · [`Collatz.Precision.carry_cover`](lean/Collatz/Precision/CarryBound.lean#L48) · [`Collatz.Precision.endpoint_of_digits`](lean/Collatz/Precision/CarryBound.lean#L71) · [`Collatz.Precision.rees_one_of_digits`](lean/Collatz/Precision/CarryBound.lean#L87)

<a id="r8-3"></a>

### Corollary 8.3 · A joint law for the actual pair

[`cor:actualpair`](paper/main.tex#L2577) · [Audit](lean/Audit/Main.lean#L148) · **S23 and BLS**

The denominator is positive for the whole stated range at large length. The endpoint set ranges over arbitrary subsets of the odd residues, including the empty set.

[`Collatz.Rees.Schedule.joint_error`](lean/Collatz/Rees/Projection.lean#L79) · [`Collatz.Precision.Conclusions.pairs`](lean/Collatz/Precision/Conclusions.lean#L34) · [`Collatz.Precision.Conclusions.conditional_law`](lean/Collatz/Precision/Conclusions.lean#L60)

<a id="r8-4"></a>

### Corollary 8.4 · Future waiting times and decrease

[`cor:future`](paper/main.tex#L2616) · [Audit](lean/Audit/Main.lean#L156) · **S23 and BLS**

Each list stores the numbers of zeros between successive ones. The variation bound quantifies over all predicates on the full list space. The high endpoint event is a union over all allowed future odd times.

[`Collatz.Continuation.Predictions`](lean/Collatz/Continuation/Main.lean#L30) · [`Collatz.Continuation.future_class`](lean/Collatz/Continuation/Transfer.lean#L47) · [`Collatz.Continuation.model_product`](lean/Collatz/Continuation/Model.lean#L35) · [`Collatz.Continuation.long_change`](lean/Collatz/Continuation/Model.lean#L88) · [`Collatz.Continuation.fast_change`](lean/Collatz/Continuation/Model.lean#L109) · [`Collatz.Continuation.deterministic`](lean/Collatz/Continuation/Descent.lean#L39) · [`Collatz.Continuation.Source.atom`](lean/Collatz/Continuation/Transfer.lean#L55) · [`Collatz.Continuation.Source.variation`](lean/Collatz/Continuation/Transfer.lean#L79) · [`Collatz.Continuation.Source.descent`](lean/Collatz/Continuation/Descent.lean#L91) · [`Collatz.Continuation.window`](lean/Collatz/Continuation/Main.lean#L71) · [`Collatz.Continuation.starting_class`](lean/Collatz/Continuation/Main.lean#L108) · [`Collatz.Precision.Conclusions.predictions_mono`](lean/Collatz/Precision/CommonWidth.lean#L32) · [`Collatz.Precision.Conclusions.joint_predictions`](lean/Collatz/Precision/CommonWidth.lean#L95)

<a id="r8-5"></a>

### Corollary 8.5 · A simultaneous decrease from the odd endpoint

[`cor:reesdecrease`](paper/main.tex#L2688) · [Audit](lean/Audit/Main.lean#L184) · **S23 and BLS**

The event uses the threshold from Rees (4.2.2) throughout the enlarged range from p/4 to p. The conditional form works if four times p bits are available. The last proof decreases the width to give the unconditional statement at every positive length.

[`Collatz.Continuation.fails`](lean/Collatz/Continuation/Rees.lean#L21) · [`Collatz.Continuation.rate_comparison`](lean/Collatz/Continuation/Rees.lean#L24) · [`Collatz.Continuation.rate_budget`](lean/Collatz/Continuation/Rees.lean#L32) · [`Collatz.Continuation.Predictions.decrease`](lean/Collatz/Continuation/Rees.lean#L44) · [`Collatz.Continuation.rees_decrease`](lean/Collatz/Continuation/Rees.lean#L66)

<a id="r8-6"></a>

### Theorem 8.6 · A fixed number of odd inputs on a translated interval

[`thm:translated`](paper/main.tex#L2720) · [Audit](lean/Audit/Main.lean#L196) · **S23 and BLS**

The budget uses two multiplicative inequalities, equivalent to the positive part of the logarithm in the paper. The class at the end tests the shortcut iterate and may be even. The unrestricted formula refines a ternary class in three ways. Any positive shift solving the congruence works in the predecessor argument. Each part contributes a third of the main term.

[`Collatz.IntegerWindow.FitsInterval`](lean/Collatz/IntegerWindow/Main.lean#L23) · [`Collatz.IntegerWindow.starts`](lean/Collatz/IntegerWindow/Lifts.lean#L24) · [`Collatz.IntegerWindow.count`](lean/Collatz/IntegerWindow/Lifts.lean#L126) · [`Collatz.IntegerWindow.local_bound`](lean/Collatz/IntegerWindow/Slices.lean#L47) · [`Collatz.IntegerWindow.sum_bound`](lean/Collatz/IntegerWindow/Slices.lean#L80) · [`Collatz.IntegerWindow.translated`](lean/Collatz/IntegerWindow/Main.lean#L73) · [`Collatz.IntegerWindow.unrestricted`](lean/Collatz/IntegerWindow/Predecessor.lean#L25) · [`Collatz.IntegerWindow.split_class`](lean/Collatz/IntegerWindow/Predecessor.lean#L53) · [`Collatz.IntegerWindow.predecessor_iff`](lean/Collatz/IntegerWindow/Predecessor.lean#L112) · [`Collatz.IntegerWindow.predecessor_count`](lean/Collatz/IntegerWindow/Predecessor.lean#L135) · [`Collatz.IntegerWindow.third`](lean/Collatz/IntegerWindow/Arbitrary.lean#L26) · [`Collatz.IntegerWindow.all_starts`](lean/Collatz/IntegerWindow/Arbitrary.lean#L71)

<a id="r8-7"></a>

### Corollary 8.7 · Fixed words before and after the interval test

[`cor:flanks`](paper/main.tex#L2794) · [Audit](lean/Audit/Main.lean#L222) · **S23 and BLS**

The pointwise reduction preserves the half-open interval and both congruences. The main term is simplified after rescaling by the number of odd prefix steps. The leading and trailing words may have length zero. The reduction permits an arbitrary predicate at the entrance to the middle block. The two results specialize it to an odd input and to no initial restriction.

[`Collatz.IntegerWindow.select_class`](lean/Collatz/IntegerWindow/Words.lean#L77) · [`Collatz.IntegerWindow.suffix`](lean/Collatz/IntegerWindow/Words.lean#L84) · [`Collatz.IntegerWindow.prefix_map`](lean/Collatz/IntegerWindow/Words.lean#L138) · [`Collatz.IntegerWindow.frame_count`](lean/Collatz/IntegerWindow/Flanks.lean#L60) · [`Collatz.IntegerWindow.expected_eq`](lean/Collatz/IntegerWindow/Flanks.lean#L97) · [`Collatz.IntegerWindow.fixed_words`](lean/Collatz/IntegerWindow/Flanks.lean#L101) · [`Collatz.IntegerWindow.placed`](lean/Collatz/IntegerWindow/Flanks.lean#L23) · [`Collatz.IntegerWindow.placed_count`](lean/Collatz/IntegerWindow/Flanks.lean#L33) · [`Collatz.IntegerWindow.freeFramed`](lean/Collatz/IntegerWindow/Flanks.lean#L31) · [`Collatz.IntegerWindow.free_frame_count`](lean/Collatz/IntegerWindow/Flanks.lean#L73) · [`Collatz.IntegerWindow.free_expected_eq`](lean/Collatz/IntegerWindow/Flanks.lean#L124) · [`Collatz.IntegerWindow.free_fixed_words`](lean/Collatz/IntegerWindow/Flanks.lean#L128)

<a id="r8-8"></a>

### Proposition 8.8 · Atom and support restrictions

[`prop:limits`](paper/main.tex#L2839) · [Audit](lean/Audit/Main.lean#L248) · **Internal**

Upper bounds on atom sizes are hypotheses of the two necessary conditions. The fixed-total statement counts the half-open joint cells with positive probability.

[`Collatz.Precision.Limits.all_ones`](lean/Collatz/Precision/Limits.lean#L31) · [`Collatz.Precision.Limits.support`](lean/Collatz/Precision/Limits.lean#L45) · [`Collatz.Precision.Limits.compare_base`](lean/Collatz/Precision/Limits.lean#L83) · [`Collatz.Precision.Limits.raw`](lean/Collatz/Precision/Limits.lean#L127) · [`Collatz.Precision.Limits.actual`](lean/Collatz/Precision/Limits.lean#L134) · [`Collatz.Precision.Limits.cell_count`](lean/Collatz/Precision/Cells.lean#L25)
