# Verification index

[Article](paper/main.pdf) · [TeX](paper/main.tex) · [Build and checks](README.md#building-and-checking) · [Paper statements](lean/Statements.lean) · [Inputs and premises](lean/Closure.lean) · [Source audit](lean/Audit.lean)

## Scope

The index covers **all 20 numbered results**. Each entry gives the statement in the TeX source, its Lean types and definitions, and links to the main proof and selected intermediate steps. Names are relative to `Crossings`. The input column describes the proof of the numbered assertion. A supplementary assertion in the same entry can have different dependencies.

* **ST** stands for `External.Schlickewei`, the rational case of the Subspace Theorem. **NP** stands for `External.NewtonPuiseux` over algebraically closed fields of characteristic zero. Seven numbered results use ST alone, eleven use both inputs and two use neither. These are dependencies of the proofs given here. No claim of logical necessity is intended.
* Both inputs are propositions. The proofs take them as arguments. The [input file](lean/Crossings/External.lean) contains the definitions, the ultrafilter contradiction for rational forms and the deduction of simultaneous branches. [Closure.lean](lean/Closure.lean) checks the formulas by definitional equality. The external proofs themselves are not supplied.
* The words **independent** and **algebraic** concern fields of equivalence classes of sequences. The finite theorems use nonvanishing for bounded descriptions, with all proposed descriptions tested after the shared complex parameters have been substituted.
* The code has a single local dependency graph, rooted at [Crossings.lean](lean/Crossings.lean). In particular it imports no Diophantine result from any of the earlier Collatz developments.

## The two inputs

**ST.** In dimension $n\ge2$, fix a finite set of rational places containing infinity. At each such place take $n$ independent rational linear forms in $n$ variables. For every real $\delta>0$, the nonzero integer vectors for which the product of the local absolute values is strictly below the negative $\delta$ power of the sup norm lie in finitely many rational hyperplanes. The infinity norm is the maximum absolute coordinate. At a prime $p$ the normalization is $|p|_p=p^{-1}$. This is the rational specialization of [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). Each exceptional proper rational subspace lies in a rational hyperplane, represented by a nonzero normal. Primitivity is used in the reduction. It is not required by this input.

**NP.** For an algebraically closed field $k$ of characteristic zero, a nonconstant monic polynomial over $k[[T]]$, separable over its fraction field, splits after one substitution $T\mapsto T^m$ with $m>0$. This is [Mannaa and Coquand, Theorem 1.9](https://arxiv.org/pdf/1304.6770#page=6). The definition uses `PowerSeries.expand` and tests separability after mapping to `FractionRing`. The constant monic case is proved in `NewtonPuiseux.split_monic`. At the application the coefficient field is an algebraic closure of the field of bounded-height sequences. The parameter ranges over fields in `Type`, which includes that particular closure.

## Reading the statements

The ultrafilter is on $\mathbb N$. Changing finitely many terms has no effect. The condition $(\mathcal U:\mathrm{Filter}\ \mathbb N)\le\mathrm{atTop}$ expresses nonprincipality. A scale contains a real sequence and its divergence to infinity. In a window the initial integer is `x n`, the number of steps is `J n`, and `H n` is the scale. The predicates use eventual positivity and limits along the same ultrafilter. A witness for `Window` stores two limits, the duration and initial height. Its existence is equivalent to positivity and two linear growth bounds once the scale tends to infinity. No regularity or independence is assumed of the profile. Time and level sets are subsets of the real line, with open endpoints as in the text.

Finite heights `bits` are in base two. Rational heights and the profile `p` use natural logarithms. A bit level $m$ has normalized level $m\log(2)/H$. The bit height is $\log_2(n+1)$ even for inserted ordinary inputs. At a zero rational the real-valued Lean function `w` uses zero as a placeholder. Values on nonzero arguments satisfy the valuation laws. Statements needing the convention $w(0)=+\infty$ split off zero or impose a condition only when the relevant term is nonzero. In particular the minimum rule includes a nonvanishing conclusion.

The two base fields used for observations live inside the complex ultrapower. `tiny` is the image of $K$. `wideC` is the image of $\widehat B_H$. `enlarge` denotes subfield closure after adjoining the named parameters. A stronger intermediate event also adjoins the initial state to the intercept field. The final state conclusion uses the smaller field in the paper. In pair tests the coordinate order is all intercepts followed by all slopes, a permutation of the coordinates in the text.

The predicates `LimitLaw`, `Lawful`, `DiscountLaw`, `PointLaw` and `ProductGap` separate the arithmetic and finite parts of the proof. They are supplied by proved results in [Last.lean](lean/Crossings/Applications/Last.lean) and [ProductGap.lean](lean/Crossings/Applications/ProductGap.lean). A theorem inside an auxiliary namespace can accept one of these predicates as an argument. Use the main declarations below to see the statements after that argument has been discharged.

## Numbered results

| Result | Subject | External inputs |
| --- | --- | --- |
| [Theorem 1.1](#r1-1) | Finite windows and the two uniform counts | ST and NP |
| [Lemma 2.1](#r2-1) | Change of basis over small rational sequences | ST |
| [Lemma 2.2](#r2-2) | Independence and the minimum rule | ST |
| [Lemma 2.3](#r2-3) | Arbitrary prime exponents | ST |
| [Lemma 3.1](#r3-1) | Integral dependence and conjugate valuations | ST |
| [Lemma 3.2](#r3-2) | The gap in a fixed finite extension | ST and NP |
| [Theorem 4.1](#r4-1) | Last crossings, simultaneous independence and maximality | ST and NP |
| [Lemma 4.2](#r4-2) | Countably many classes of times | ST and NP |
| [Proposition 4.3](#r4-3) | Simultaneous length and prime discounts | ST |
| [Corollary 4.4](#r4-4) | Independent times under an endpoint condition | ST and NP |
| [Proposition 5.1](#r5-1) | Separation at specified dates | ST |
| [Theorem 5.2](#r5-2) | Sampling with individual height scales | ST and NP |
| [Corollary 5.3](#r5-3) | All last crossings and their enlargements | ST and NP |
| [Corollary 5.4](#r5-4) | Three clocks on the same trajectory | ST and NP |
| [Theorem 6.1](#r6-1) | Recovering the surviving measure from finite counts | ST and NP |
| [Corollary 6.2](#r6-2) | Testing a parity word and the endpoint | ST and NP |
| [Proposition 6.3](#r6-3) | Random prefixes with positive drift | ST and NP |
| [Theorem 6.4](#r6-4) | Prescription by aligned parity blocks | Neither |
| [Lemma 6.5](#r6-5) | The finite block test | Neither |
| [Theorem 6.6](#r6-6) | Three terms without parameters | ST |

<a id="r1-1"></a>

### Theorem 1.1 · Finite windows and the two uniform counts

[`th:shortfinite`](paper/main.tex#L197) · [Audit](lean/Statements.lean#L7)

The entry point is `finite_trajectories_endpoint`. Part 2 uses $H_0\le(1-\epsilon)N$ and $H_N\ge(\gamma-1)\epsilon N$. The earlier `finite_trajectories` has a stronger terminal hypothesis. Both estimates in the paper use one positive tolerance and one integer threshold, chosen before the length, initial value, parameter list and level endpoints. The formal conclusion holds for arbitrary $\epsilon$ in the finite inequality, which includes the stated range. It keeps the moved dates distinct in every allowed choice. This stronger requirement suffices for the paper's lower bounds. The bracketing test also covers last dates selected from individually perturbed heights.

A test is stored in at most $M$ slots, with unused slots padded by zero. Prime exponents are signed integers with no height cap. Separate degree bounds apply to parameters and observations. `bad_iff_equation` equates this encoding with a nonzero multivariate polynomial after specialization at a vector in $\mathbb C^s$, for every nonnegative coefficient budget. `robust_equations` checks all allowed moves and both choices of observation. The construction works for $s=0$ as well. The bounded shift and signed prime-product versions use an odd base greater than one. The two starts $3^N-1$ and $3^N-2^N$ occur explicitly in `power_examples`.

**ST and NP** [`Finite.finite_trajectories_endpoint`](lean/Crossings/Applications/Endpoint.lean#L76) · [`Finite.finite_trajectories`](lean/Crossings/Applications/FiniteResults.lean#L95) · [`Finite.bounded_power`](lean/Crossings/Applications/FiniteResults.lean#L28) · [`Finite.shifted_power`](lean/Crossings/Applications/FiniteResults.lean#L35) · [`Finite.power_examples`](lean/Crossings/Applications/FiniteResults.lean#L107)

**Proof details** [`Finite.shortfinite`](lean/Crossings/Applications/FiniteResults.lean#L22) · [`Geometry.Window.lawful`](lean/Crossings/Applications/Last.lean#L76) · [`Geometry.Window.boundedLaw`](lean/Crossings/Applications/Last.lean#L83) · [`Geometry.Window.shiftedLaw`](lean/Crossings/Applications/Last.lean#L87) · [`Finite.bad_iff_equation`](lean/Crossings/Finite/Encoding.lean#L199) · [`Finite.robust_equations`](lean/Crossings/Finite/Encoding.lean#L262) · [`Finite.minimum_budget`](lean/Crossings/Finite/Encoding.lean#L280) · [`Finite.noisy_bracket`](lean/Crossings/Finite/Time.lean#L134) · [`Finite.hits_odd`](lean/Crossings/Finite/Time.lean#L110) · [`Finite.hits_strict`](lean/Crossings/Finite/Time.lean#L120) · [`Finite.bad_transfer`](lean/Crossings/Finite/Lift.lean#L126) · [`Finite.level_lower`](lean/Crossings/Finite/Testing.lean#L222) · [`Finite.date_lower`](lean/Crossings/Finite/Testing.lean#L211) · [`Finite.shortfinite_of_limits`](lean/Crossings/Finite/Uniform.lean#L272) · [`Finite.seven_example`](lean/Crossings/Finite/Examples.lean#L139) · [`Finite.three_quarters`](lean/Crossings/Finite/Examples.lean#L73) · [`Finite.boundary_test`](lean/Crossings/Finite/Examples.lean#L113)

**Definitions** [`step`](lean/Crossings/Parities.lean#L14) · [`bits`](lean/Crossings/Profiles.lean#L13) · [`gamma`](lean/Crossings/Profiles.lean#L14) · [`ratHeight`](lean/Crossings/Normalization.lean#L13) · [`Finite.Point`](lean/Crossings/Finite/Observation.lean#L23) · [`Finite.shortcut`](lean/Crossings/Finite/Observation.lean#L28) · [`Finite.states`](lean/Crossings/Finite/Observation.lean#L30) · [`Finite.pairs`](lean/Crossings/Finite/Observation.lean#L33) · [`Finite.Format`](lean/Crossings/Finite/Observation.lean#L36) · [`Finite.Test`](lean/Crossings/Finite/Tests.lean#L19) · [`Finite.Test.admits`](lean/Crossings/Finite/Tests.lean#L25) · [`Finite.Bad`](lean/Crossings/Finite/Tests.lean#L35) · [`Finite.Equation`](lean/Crossings/Finite/Encoding.lean#L104) · [`Finite.Equation.poly`](lean/Crossings/Finite/Encoding.lean#L123) · [`Finite.Tested`](lean/Crossings/Finite/Encoding.lean#L251) · [`Finite.Pass`](lean/Crossings/Finite/Observation.lean#L41) · [`Finite.Moves`](lean/Crossings/Finite/Observation.lean#L48) · [`Finite.hits`](lean/Crossings/Finite/Observation.lean#L50) · [`Finite.Reaches`](lean/Crossings/Finite/Observation.lean#L53) · [`Finite.Robust`](lean/Crossings/Finite/Observation.lean#L59) · [`Finite.Levels`](lean/Crossings/Finite/Observation.lean#L68) · [`Finite.Dates`](lean/Crossings/Finite/Observation.lean#L64) · [`Finite.levelCount`](lean/Crossings/Finite/Observation.lean#L108) · [`Finite.dateCount`](lean/Crossings/Finite/Observation.lean#L114) · [`Finite.Band`](lean/Crossings/Finite/Observation.lean#L123) · [`Finite.bitMin`](lean/Crossings/Finite/Observation.lean#L121) · [`Finite.LevelBound`](lean/Crossings/Finite/Uniform.lean#L144) · [`Finite.DateBound`](lean/Crossings/Finite/Uniform.lean#L150) · [`Finite.endpointHyp`](lean/Crossings/Finite/Uniform.lean#L268) · [`Finite.SignedShift`](lean/Crossings/Orbit/Shift.lean#L12) · [`Finite.shiftHyp`](lean/Crossings/Orbit/Shift.lean#L18) · [`Finite.boundedHyp`](lean/Crossings/Orbit/Shift.lean#L21) · [`Finite.starts`](lean/Crossings/Finite/Laws.lean#L184) · [`Finite.LimitLaw`](lean/Crossings/Finite/Laws.lean#L21) · [`Finite.Lawful`](lean/Crossings/Finite/Laws.lean#L33) · [`Finite.DiscountLaw`](lean/Crossings/Finite/Laws.lean#L178) · [`Finite.Equation.low`](lean/Crossings/Finite/Encoding.lean#L118) · [`Finite.Equation.coeff`](lean/Crossings/Finite/Encoding.lean#L120) · [`Finite.shared`](lean/Crossings/Finite/Encoding.lean#L21) · [`Finite.gain`](lean/Crossings/Finite/Uniform.lean#L81) · [`Finite.levels`](lean/Crossings/Finite/Observation.lean#L77) · [`Finite.tuples`](lean/Crossings/Finite/Observation.lean#L84) · [`Finite.number`](lean/Crossings/Finite/Observation.lean#L93)

<a id="r2-1"></a>

### Lemma 2.1 · Change of basis over small rational sequences

[`lem:transport`](paper/main.tex#L418) · [Audit](lean/Statements.lean#L97)

The index type is a nonempty finite type. At each selected place, independence of the new list and containment in the original span express the basis hypothesis because the lengths agree. The outside cost is the eventual sum of logarithmic maximum norms. Both the vector and the bases are taken in the height field of the given scale. The construction chooses a box of exponents, extends the forms by coordinate projections and reduces to fixed rational forms on primitive integer vectors. Dimension one is dealt with separately.

**ST alone** [`Arithmetic.Scale.transport`](lean/Crossings/Arithmetic/Transport.lean#L85)

**Proof details** [`External.no_exponential_saving`](lean/Crossings/External.lean#L48) · [`Arithmetic.height_formula`](lean/Crossings/Arithmetic/Local.lean#L219) · [`Arithmetic.product_formula`](lean/Crossings/Arithmetic/Local.lean#L155) · [`Arithmetic.Scale.fixed`](lean/Crossings/Arithmetic/FixedForms.lean#L143) · [`Arithmetic.Scale.grid_cost`](lean/Crossings/Arithmetic/Transport.lean#L70) · [`Arithmetic.growth_barrier`](lean/Crossings/Arithmetic/Growth.lean#L18) · [`Arithmetic.Scale.w_spec`](lean/Crossings/Arithmetic/Scaled.lean#L25) · [`Arithmetic.Scale.closed_small`](lean/Crossings/Arithmetic/Products.lean#L232) · [`Arithmetic.Scale.closed_L`](lean/Crossings/Arithmetic/Products.lean#L235)

**Definitions** [`External.Place`](lean/Crossings/External.lean#L22) · [`External.Forms`](lean/Crossings/External.lean#L28) · [`External.localAbs`](lean/Crossings/External.lean#L23) · [`External.evalForm`](lean/Crossings/External.lean#L29) · [`External.localProduct`](lean/Crossings/External.lean#L30) · [`External.supHeight`](lean/Crossings/External.lean#L33) · [`External.Schlickewei`](lean/Crossings/External.lean#L39) · [`Arithmetic.Ultra`](lean/Crossings/Arithmetic/Limits.lean#L15) · [`Arithmetic.Q`](lean/Crossings/Arithmetic/Limits.lean#L16) · [`Arithmetic.seq`](lean/Crossings/Arithmetic/Limits.lean#L17) · [`Arithmetic.Scale`](lean/Crossings/Arithmetic/Limits.lean#L56) · [`Arithmetic.Scale.Bdd`](lean/Crossings/Arithmetic/Limits.lean#L81) · [`Arithmetic.Scale.L`](lean/Crossings/Arithmetic/Fields.lean#L99) · [`Arithmetic.Scale.small`](lean/Crossings/Arithmetic/Fields.lean#L102) · [`Arithmetic.Scale.K`](lean/Crossings/Arithmetic/Fields.lean#L114) · [`Arithmetic.Scale.h`](lean/Crossings/Arithmetic/Fields.lean#L129) · [`Arithmetic.Scale.w`](lean/Crossings/Arithmetic/Scaled.lean#L22) · [`Arithmetic.cost`](lean/Crossings/Arithmetic/Cost.lean#L43) · [`Arithmetic.Scale.A`](lean/Crossings/Arithmetic/Cost.lean#L94) · [`Arithmetic.Growth`](lean/Crossings/Arithmetic/Fields.lean#L18) · [`Arithmetic.Scale.Rate`](lean/Crossings/Arithmetic/Limits.lean#L84) · [`Arithmetic.Scale.big`](lean/Crossings/Arithmetic/Fields.lean#L86) · [`Arithmetic.Scale.little`](lean/Crossings/Arithmetic/Fields.lean#L92)

<a id="r2-2"></a>

### Lemma 2.2 · Independence and the minimum rule

[`lem:monomials`](paper/main.tex#L482) · [Audit](lean/Statements.lean#L143)

The one-sided denominator tail `E` is used twice, for an element and its inverse. `SU_iff` recovers the absolute outside sum at the scale in the article. The independence theorem allows any index type. For the minimum rule the family is finite and nonempty, the coefficients in $K$ are nonzero, and the conclusion exhibits an index attaining the minimum. The proof of the rule also handles a place outside the original finite set.

**ST alone** [`Arithmetic.Scale.monomials`](lean/Crossings/Applications/Units.lean#L63) · [`Arithmetic.Scale.monomial_value`](lean/Crossings/Applications/Units.lean#L73)

**Proof details** [`Arithmetic.absoluteOutside_eq`](lean/Crossings/Applications/Units.lean#L24) · [`Arithmetic.Scale.SU_iff`](lean/Crossings/Applications/Units.lean#L33) · [`Arithmetic.Scale.sum_weights`](lean/Crossings/Applications/Units.lean#L45) · [`Arithmetic.Scale.SU.balance`](lean/Crossings/Arithmetic/Units.lean#L51) · [`Arithmetic.Scale.SU.criterion`](lean/Crossings/Arithmetic/Units.lean#L60) · [`Arithmetic.Scale.units_li`](lean/Crossings/Arithmetic/Units.lean#L125) · [`Arithmetic.Scale.units_min`](lean/Crossings/Arithmetic/Units.lean#L149)

**Definitions** [`Arithmetic.absoluteOutside`](lean/Crossings/Applications/Units.lean#L22) · [`Arithmetic.lv`](lean/Crossings/Arithmetic/Local.lean#L71) · [`Arithmetic.tail`](lean/Crossings/Arithmetic/Local.lean#L270) · [`Arithmetic.Scale.E`](lean/Crossings/Arithmetic/Scaled.lean#L111) · [`Arithmetic.Scale.e`](lean/Crossings/Arithmetic/Scaled.lean#L121) · [`Arithmetic.Scale.SU`](lean/Crossings/Arithmetic/Units.lean#L40)

<a id="r2-3"></a>

### Lemma 2.3 · Arbitrary prime exponents

[`lem:unrestricted`](paper/main.tex#L516) · [Audit](lean/Statements.lean#L170)

A product has a finite list of fixed primes. The list may vary between products. A finite relation is tested at a larger scale given by the maximum height of relative products. The unrestricted independence statement is over $L_H$. For any fixed prime set, `algebraic_wide` transfers an equation to the bounded-exponent field for that same set. `unrestricted` permits any prescribed finite set of extra primes. The tuple assertion `ai_wideAll` applies to elements of $L_H$. Arbitrary complex parameters are introduced later.

**ST alone** [`Arithmetic.Scale.arbitrary_products`](lean/Crossings/Applications/Units.lean#L85) · [`Arithmetic.Scale.algebraic_wide`](lean/Crossings/Arithmetic/Transfer.lean#L141) · [`Arithmetic.Scale.unrestricted`](lean/Crossings/Arithmetic/Transfer.lean#L159) · [`Arithmetic.Scale.ai_wideAll`](lean/Crossings/Arithmetic/Transfer.lean#L109)

**Proof details** [`Arithmetic.Scale.unrestricted_li`](lean/Crossings/Arithmetic/Larger.lean#L262) · [`Arithmetic.Scale.pwr_iff`](lean/Crossings/Arithmetic/Products.lean#L140) · [`Arithmetic.Scale.B_iff`](lean/Crossings/Arithmetic/ArithmeticData.lean#L128) · [`Arithmetic.Scale.w_pow`](lean/Crossings/Arithmetic/Products.lean#L247) · [`Arithmetic.Scale.algebraic_wideAll`](lean/Crossings/Arithmetic/Transfer.lean#L149) · [`Arithmetic.Scale.ai_wide`](lean/Crossings/Arithmetic/Transfer.lean#L94) · [`Arithmetic.Scale.divide_pure`](lean/Crossings/Arithmetic/Products.lean#L254)

**Definitions** [`Arithmetic.Pr`](lean/Crossings/Arithmetic/Products.lean#L12) · [`Arithmetic.Exp`](lean/Crossings/Arithmetic/Products.lean#L13) · [`Arithmetic.pwr`](lean/Crossings/Arithmetic/Products.lean#L17) · [`Arithmetic.prodRat`](lean/Crossings/Arithmetic/Products.lean#L20) · [`Arithmetic.Pure`](lean/Crossings/Arithmetic/Products.lean#L32) · [`Arithmetic.Scale.BP`](lean/Crossings/Arithmetic/ArithmeticData.lean#L28) · [`Arithmetic.Scale.B`](lean/Crossings/Arithmetic/ArithmeticData.lean#L31) · [`Arithmetic.Scale.wide`](lean/Crossings/Arithmetic/Fractions.lean#L104) · [`Arithmetic.Scale.wideAll`](lean/Crossings/Arithmetic/Fractions.lean#L107)

<a id="r3-1"></a>

### Lemma 3.1 · Integral dependence and conjugate valuations

[`lem:unit`](paper/main.tex#L603) · [Audit](lean/Statements.lean#L204)

The ring in the text is the zero set of the limiting outside denominator cost. The formal proof checks integrality under monic equations and the absolute summability needed for a basis inequality over all standard places. In the finite box argument the pivot order compares weights first, then breaks ties lexicographically. The formal boxes use upper bounds $d_i+n$ and $b+l$, so the allowed translates have upper bounds $n$ and $l$. Reindexing gives the same iterated estimate as in the article.

The three conclusions describe the integral part of $B$ as a span, bound every coefficient of the monic minimal equation and give equality of conjugate values. The last theorem accepts a valuation in a receiving field agreeing on $B$ and a root of the minimal equation. Its hypotheses on multiplication and addition specify the meaning of a valuation in the zero convention above. Existence of a valuation extension is not an additional input to the trace arguments.

**ST alone** [`Arithmetic.Scale.integral_combination`](lean/Crossings/Gap/Consequences.lean#L71) · [`Arithmetic.Scale.integral_minpoly`](lean/Crossings/Gap/Consequences.lean#L85) · [`Arithmetic.Scale.integral_conjugate_weight`](lean/Crossings/Gap/Consequences.lean#L92)

**Proof details** [`Arithmetic.Scale.integral`](lean/Crossings/Arithmetic/Roots.lean#L177) · [`Arithmetic.Scale.e_inv`](lean/Crossings/Arithmetic/Scaled.lean#L182) · [`Arithmetic.Scale.E_limit`](lean/Crossings/Arithmetic/Scaled.lean#L123) · [`Arithmetic.Scale.basis_bound`](lean/Crossings/Arithmetic/Budget.lean#L64) · [`Gap.Data.weightSpace_derivation`](lean/Crossings/Gap/Consequences.lean#L38) · [`Gap.Data.pivot_basis`](lean/Crossings/Gap/Pivots.lean#L132) · [`Gap.Data.top_minimum`](lean/Crossings/Gap/Weights.lean#L185) · [`Gap.Data.base_iff`](lean/Crossings/Gap/Integral.lean#L156) · [`Gap.Data.minpoly_coeff`](lean/Crossings/Gap/Integral.lean#L167) · [`Gap.Data.conjugate_weight`](lean/Crossings/Gap/Conjugates.lean#L181) · [`Gap.Data.frame_laurent_iff`](lean/Crossings/Gap/Consequences.lean#L49)

**Definitions** [`Arithmetic.Scale.O`](lean/Crossings/Arithmetic/Scaled.lean#L160) · [`Arithmetic.Scale.data`](lean/Crossings/Arithmetic/ArithmeticData.lean#L92) · [`Gap.Data.weightSpace`](lean/Crossings/Gap/Consequences.lean#L18) · [`Gap.Data.R`](lean/Crossings/Gap/Conjugates.lean#L17) · [`Gap.Data`](lean/Crossings/Gap/Data.lean#L17)

<a id="r3-2"></a>

### Lemma 3.2 · The gap in a fixed finite extension

[`lem:algshort`](paper/main.tex#L681) · [Audit](lean/Statements.lean#L240)

The extension is an intermediate field of $L$ finite-dimensional over $B$. This expresses the same condition as a finite extension inside $B'$. The positive threshold precedes the variable element. Its test is $e(z^{-1})<\eta$ for integral $z$. The height consequence and the application to arbitrarily small integral vector-space bases are separate declarations.

The formal proof constructs the Euler operators and uses $P'(z)$ to control denominators. Integrality of $P'(z)^2 D y$ yields the required bound as the generator varies. At both ends of each variable it retains the original independent variables as coefficients and substitutes $x_h T^{\pm m}$. This prevents cancellation of distinct monomials of equal order. NP gives all branches over a common ramified copy. The formal trace bounds, recovery of simultaneous eigenvectors and descent to $B$ supply the gap. The trace-space argument and the differentiation rules are proved here.

**ST and NP** [`Arithmetic.Scale.gap`](lean/Crossings/Gap/Consequences.lean#L107) · [`Arithmetic.Scale.gap_height`](lean/Crossings/Gap/Consequences.lean#L114) · [`Arithmetic.Scale.small_integral_bases`](lean/Crossings/Gap/Consequences.lean#L121)

**Proof details** [`External.NewtonPuiseux.split_monic`](lean/Crossings/External.lean#L85) · [`External.simultaneous_branches`](lean/Crossings/External.lean#L96) · [`Gap.Data.jac_clears`](lean/Crossings/Gap/Preservation.lean#L23) · [`Gap.Data.jac_cost`](lean/Crossings/Gap/Preservation.lean#L128) · [`Gap.Data.preserve`](lean/Crossings/Gap/Preservation.lean#L150) · [`Gap.Data.frame_derivations`](lean/Crossings/Gap/Characters.lean#L160) · [`Gap.Data.splitting_chart`](lean/Crossings/Gap/Chart.lean#L136) · [`Gap.Data.branches`](lean/Crossings/Gap/Branch.lean#L126) · [`Gap.Data.branch_trace`](lean/Crossings/Gap/Recovery.lean#L53) · [`TraceData.recover`](lean/Crossings/Traces.lean#L103) · [`Gap.Data.joint_descent`](lean/Crossings/Gap/Descent.lean#L125) · [`Gap.Data.generator_gap`](lean/Crossings/Gap/Uniform.lean#L20) · [`Gap.Data.gap`](lean/Crossings/Gap/Uniform.lean#L35)

**Definitions** [`External.NewtonPuiseux`](lean/Crossings/External.lean#L78) · [`Gap.Data.jac`](lean/Crossings/Gap/Preservation.lean#L18) · [`Gap.Data.Short`](lean/Crossings/Gap/Preservation.lean#L144) · [`Gap.Data.integralSpace`](lean/Crossings/Gap/TraceModel.lean#L77)

<a id="r4-1"></a>

### Theorem 4.1 · Last crossings, simultaneous independence and maximality

[`th:shortcross`](paper/main.tex#L886) · [Audit](lean/Statements.lean#L279)

Start with `last_crossing_sequences`. Its data are an ultrafilter, a divergent scale, eventually positive integer starts and linear bounds on duration and initial log height. The result supplies a window before quantifying over the parameter set. `RationalHit` uses two rational sequences, both of normalized height tending to zero, satisfying the affine equation for the actual word between last crossings. It agrees at ordered cuts with the common-intercept definition `Shadow`. Their unions of open intervals and survivor sets agree.

`LastCrossings` packages the even-step correction, strictness for almost every upper cutoff, necessary conditions for equality, the image measure on the time axis, and the two sampling and maximality statements. `measured_levels` proves the quantitative estimates with ST alone. The cap is a supremum over ordered interval lists. `cap_eq_familySup` connects it to arbitrary finite families with disjoint interiors. The formal proof can approximate the open set and its time image by compact sets before refining the gaps in a fixed family. This keeps the initial even counts.

`Both` quantifies over all representatives of the given times. `EitherAtSome` only asks for one independence conclusion at some representatives. Proving the result for this weaker event also obstructs each observation separately inside a removed component. The date lemma identifies all allowed perturbations with the dates of the same normalized limit at a survivor. `AtomlessOn` allows different finite atomless measures in the different coordinates. `IsCantor` means homeomorphism with the space of infinite binary sequences. The compact binary construction gives a single set for all arities, for each fixed list, in any Borel restriction with uncountably many survivors.

**Maximality from pairs.** The field `LastCrossings.maximal` uses all arities. The separate declaration `pair_maximal` needs only pairs and uses neither external input. On the larger Borel set it suffices that one independence property hold at some representatives for almost every pair. `ArticleChecks.pair_maximal_at_two` takes the empty parameter list, the two exact last crossings and both independence assertions, as in the paper.

**ST and NP** [`Geometry.Window.last_crossing_sequences`](lean/Crossings/Applications/Windows.lean#L76) · [`Geometry.Window.last_crossings_result`](lean/Crossings/Applications/Last.lean#L44) · [`Geometry.Window.last_either`](lean/Crossings/Applications/Last.lean#L51)

**ST alone** [`Geometry.Window.measured_levels`](lean/Crossings/Applications/Windows.lean#L36) · [`Geometry.Window.odd_crossings`](lean/Crossings/Orbit/Packing.lean#L46)

**No external input** [`Geometry.Window.exists_iff`](lean/Crossings/Orbit/Setup.lean#L18) · [`Geometry.Window.pair_maximal`](lean/Crossings/Applications/MaximalPairs.lean#L17)

**Proof details** [`Geometry.Window.rational_crossings`](lean/Crossings/Applications/Windows.lean#L59) · [`Geometry.Window.removed_rational`](lean/Crossings/Applications/Windows.lean#L20) · [`Geometry.Window.survivors_rational`](lean/Crossings/Applications/Windows.lean#L28) · [`Geometry.Window.rational_link`](lean/Crossings/Applications/Windows.lean#L31) · [`Geometry.Window.robust_observe`](lean/Crossings/Applications/Dependence.lean#L132) · [`Geometry.Window.change_all`](lean/Crossings/Parameters/Affine.lean#L66) · [`Geometry.Window.shadow_word`](lean/Crossings/Orbit/Setup.lean#L86) · [`Geometry.Window.common_component`](lean/Crossings/Orbit/Setup.lean#L112) · [`Geometry.Window.class_card`](lean/Crossings/Orbit/Classes.lean#L33) · [`Geometry.Window.shortmass`](lean/Crossings/Orbit/Packing.lean#L70) · [`Geometry.Window.cap_eq_familySup`](lean/Crossings/Geometry/Families.lean#L92) · [`Geometry.Window.combinedMeasure_bounds`](lean/Crossings/Orbit/Corollaries.lean#L229) · [`Geometry.Window.last_crossings`](lean/Crossings/Geometry/Crossing.lean#L66) · [`Geometry.Window.dates_dependent`](lean/Crossings/Applications/Dependence.lean#L64) · [`Geometry.Window.removed_dependent`](lean/Crossings/Applications/Dependence.lean#L100) · [`Geometry.Window.strict_gain`](lean/Crossings/Geometry/Strict.lean#L54) · [`Geometry.Window.maximal_atomless`](lean/Crossings/Geometry/Maximal.lean#L103) · [`Geometry.Window.maximal_volume`](lean/Crossings/Geometry/Maximal.lean#L127) · [`Geometry.Window.component_constant`](lean/Crossings/Orbit/Corollaries.lean#L72) · [`Geometry.Window.chart_all_dates`](lean/Crossings/Orbit/Corollaries.lean#L51) · [`Geometry.Window.e_gap_lim`](lean/Crossings/Geometry/Gain.lean#L123) · [`Geometry.Window.event_for_dates`](lean/Crossings/Geometry/Crossing.lean#L25)

**Definitions** [`Geometry.ht`](lean/Crossings/Geometry/Basic.lean#L17) · [`Geometry.last`](lean/Crossings/Geometry/Basic.lean#L19) · [`Geometry.even`](lean/Crossings/Geometry/Basic.lean#L23) · [`Geometry.Lim`](lean/Crossings/Geometry/Basic.lean#L25) · [`Geometry.Window`](lean/Crossings/Geometry/Basic.lean#L28) · [`Geometry.Window.Within`](lean/Crossings/Orbit/States.lean#L66) · [`Geometry.Window.scale`](lean/Crossings/Orbit/States.lean#L64) · [`Geometry.Window.N`](lean/Crossings/Orbit/States.lean#L97) · [`Geometry.Window.X`](lean/Crossings/Orbit/States.lean#L100) · [`Geometry.Window.S`](lean/Crossings/Orbit/States.lean#L103) · [`Geometry.Window.p`](lean/Crossings/Geometry/Basic.lean#L88) · [`Geometry.Window.h₀`](lean/Crossings/Geometry/Basic.lean#L91) · [`Geometry.Window.θ`](lean/Crossings/Geometry/Basic.lean#L92) · [`Geometry.Window.band`](lean/Crossings/Geometry/Basic.lean#L93) · [`Geometry.Window.I`](lean/Crossings/Geometry/Basic.lean#L95) · [`Geometry.Window.q`](lean/Crossings/Geometry/Basic.lean#L97) · [`Geometry.Window.e`](lean/Crossings/Geometry/Basic.lean#L100) · [`Geometry.Window.Shadow`](lean/Crossings/Orbit/Displacement.lean#L21) · [`Geometry.Window.RationalHit`](lean/Crossings/Orbit/Setup.lean#L63) · [`Geometry.Window.removed`](lean/Crossings/Geometry/Basic.lean#L104) · [`Geometry.Window.G`](lean/Crossings/Geometry/Basic.lean#L107) · [`Geometry.Window.cap`](lean/Crossings/Geometry/Basic.lean#L110) · [`Geometry.familySup`](lean/Crossings/Geometry/Families.lean#L87) · [`Geometry.Window.RobustDate`](lean/Crossings/Geometry/Cut.lean#L135) · [`Geometry.Window.Dates`](lean/Crossings/Parameters/Affine.lean#L84) · [`Geometry.Window.stateField`](lean/Crossings/Applications/Dependence.lean#L44) · [`Geometry.Window.StateAI`](lean/Crossings/Applications/Dependence.lean#L46) · [`Geometry.Window.PairAI`](lean/Crossings/Applications/Dependence.lean#L49) · [`Geometry.Window.Both`](lean/Crossings/Applications/Dependence.lean#L54) · [`Geometry.Window.EitherAtSome`](lean/Crossings/Applications/Dependence.lean#L107) · [`Geometry.AtomlessOn`](lean/Crossings/Geometry/Maximal.lean#L54) · [`Geometry.LebesgueOn`](lean/Crossings/Geometry/Maximal.lean#L58) · [`Geometry.IsCantor`](lean/Crossings/Geometry/Cantor.lean#L19) · [`Geometry.AllDistinct`](lean/Crossings/Geometry/Cantor.lean#L25) · [`Geometry.Window.Dependent`](lean/Crossings/Geometry/Maximal.lean#L65) · [`Geometry.Window.LastCrossings`](lean/Crossings/Geometry/Crossing.lean#L36) · [`Geometry.Window.RefinedCrossings`](lean/Crossings/Geometry/Crossing.lean#L88) · [`Geometry.Window.smallField`](lean/Crossings/Parameters/Event.lean#L43) · [`Geometry.Window.coeffField`](lean/Crossings/Parameters/Event.lean#L44) · [`Geometry.Window.event`](lean/Crossings/Parameters/Event.lean#L46) · [`Geometry.Window.Simultaneous`](lean/Crossings/Parameters/Affine.lean#L116) · [`Geometry.EventData`](lean/Crossings/Geometry/Basic.lean#L77) · [`Geometry.Window.Link`](lean/Crossings/Geometry/Budget.lean#L43)

<a id="r4-2"></a>

### Lemma 4.2 · Countably many classes of times

[`lem:timeclass`](paper/main.tex#L944) · [Audit](lean/Statements.lean#L383)

`algClass` tests whether the difference of intercepts is algebraic over $B$. The theorem gives a countable family of representatives covering every exceptional intercept, measurability of the fibers, countability of the finer classes in each fiber and relative closedness. `exceptional_slopes` proves the corresponding countability for slopes over the small field with arbitrary countably many parameters. This last assertion uses neither external input.

The auxiliary double ultrapower handles converging tuples with coefficients varying in a fixed format. For each prescribed countable collection of identities and nonvanishing tests, every diagonal meeting a suitable countable family of requirements preserves them all. Algebraicity under adjoining fixed first-level constants descends for controlled sequences. This supplies the closed cover for dependence at every arity. Normalized trace gives local field inclusion. On strata of fixed degree the gap applies after the field has been fixed.

**ST and NP** [`Geometry.Window.time_class_lemma`](lean/Crossings/Applications/Last.lean#L24) · [`Geometry.Window.exceptional_intercepts`](lean/Crossings/Parameters/Classes.lean#L67)

**No external input** [`Geometry.Window.exceptional_slopes`](lean/Crossings/Parameters/Classes.lean#L40)

**Proof details** [`Parameters.choose_rows`](lean/Crossings/Parameters/Diagonal.lean#L17) · [`Parameters.diag_li`](lean/Crossings/Parameters/Diagonal.lean#L185) · [`Parameters.diag_ai`](lean/Crossings/Parameters/Diagonal.lean#L204) · [`Parameters.specialize`](lean/Crossings/Parameters/Components.lean#L227) · [`Parameters.Controlled.fsigma`](lean/Crossings/Parameters/Controlled.lean#L60) · [`Parameters.Tight.exceptional`](lean/Crossings/Parameters/Controlled.lean#L106) · [`Geometry.Window.alg_meas`](lean/Crossings/Parameters/Fibers.lean#L28) · [`Geometry.Window.algClass_origin`](lean/Crossings/Orbit/Corollaries.lean#L36) · [`Geometry.Window.vertical_tight`](lean/Crossings/Parameters/Coordinates.lean#L140) · [`Geometry.Window.horizontal_tight`](lean/Crossings/Parameters/Coordinates.lean#L126) · [`Gap.Data.local_inclusion`](lean/Crossings/Gap/Local.lean#L83) · [`Gap.Data.closed_fiber`](lean/Crossings/Gap/Local.lean#L124) · [`Gap.Data.countable_classes`](lean/Crossings/Gap/Uniform.lean#L59) · [`Geometry.Window.split_classes`](lean/Crossings/Parameters/Classes.lean#L52)

**Definitions** [`Parameters.A`](lean/Crossings/Parameters/Complex.lean#L15) · [`Parameters.tiny`](lean/Crossings/Parameters/Complex.lean#L37) · [`Parameters.wideC`](lean/Crossings/Parameters/Complex.lean#L38) · [`Parameters.enlarge`](lean/Crossings/Parameters/Complex.lean#L63) · [`Parameters.diag`](lean/Crossings/Parameters/Diagonal.lean#L65) · [`Parameters.LF`](lean/Crossings/Parameters/Diagonal.lean#L149) · [`Parameters.component`](lean/Crossings/Parameters/Components.lean#L23) · [`Parameters.ground`](lean/Crossings/Parameters/Components.lean#L155) · [`Parameters.extended`](lean/Crossings/Parameters/Components.lean#L158) · [`Parameters.Formats.Fails`](lean/Crossings/Parameters/Formats.lean#L123) · [`Geometry.Window.horizontal`](lean/Crossings/Parameters/Coordinates.lean#L16) · [`Geometry.Window.vertical`](lean/Crossings/Parameters/Coordinates.lean#L17) · [`Geometry.Window.algClass`](lean/Crossings/Parameters/Coordinates.lean#L19) · [`Geometry.Window.BClass`](lean/Crossings/Orbit/Displacement.lean#L18) · [`Geometry.Window.Fiber`](lean/Crossings/Parameters/Fibers.lean#L45) · [`Geometry.timeClass`](lean/Crossings/Geometry/TimeClass.lean#L15)

<a id="r4-3"></a>

### Proposition 4.3 · Simultaneous length and prime discounts

[`prop:shortpack`](paper/main.tex#L1108) · [Audit](lean/Statements.lean#L436)

The statement for the whole window keeps the final two-adic term. `packing` works between two arbitrary cuts with positive minimum. `packing_finset` uses an arbitrary finite family, expressed by closed intervals with disjoint interiors. Zero-length intervals cost nothing. The basis exchange permits dependent errors. `prime_discount` subtracts the sum of the actual normalized multiplicities at the fixed odd primes. Its shift is integral and in $B$, and is either zero or smaller at infinity than the starting value. The odd-unit refinement of the measure inequalities is `odd_crossings` in the preceding entry for Theorem 4.1.

**ST alone** [`Geometry.Window.full_packing`](lean/Crossings/Orbit/Packing.lean#L61) · [`Geometry.Window.packing`](lean/Crossings/Orbit/Packing.lean#L26) · [`Geometry.Window.packing_finset`](lean/Crossings/Orbit/Corollaries.lean#L159) · [`Geometry.Window.prime_discount`](lean/Crossings/Orbit/Packing.lean#L37)

**Proof details** [`Gap.Data.shorterr`](lean/Crossings/Gap/Exchange.lean#L51) · [`Geometry.Window.exchange`](lean/Crossings/Orbit/Packing.lean#L19) · [`Geometry.Window.decompose`](lean/Crossings/Orbit/Decompose.lean#L19) · [`Geometry.Window.pack_adjusted`](lean/Crossings/Orbit/Decompose.lean#L76) · [`Geometry.Window.pack_bound`](lean/Crossings/Orbit/Decompose.lean#L99) · [`Geometry.Window.budget`](lean/Crossings/Orbit/Packing.lean#L32) · [`Geometry.Window.power_budget`](lean/Crossings/Orbit/Power.lean#L155)

**Definitions** [`Geometry.Segment`](lean/Crossings/Geometry/Basic.lean#L37) · [`Geometry.Family`](lean/Crossings/Geometry/Basic.lean#L38) · [`Geometry.Packed`](lean/Crossings/Geometry/Basic.lean#L41) · [`Geometry.len`](lean/Crossings/Geometry/Basic.lean#L48) · [`Geometry.gaps`](lean/Crossings/Geometry/Basic.lean#L54) · [`Geometry.low`](lean/Crossings/Geometry/Basic.lean#L52) · [`Geometry.DisjointInteriors`](lean/Crossings/Geometry/Families.lean#L17) · [`Geometry.Budget`](lean/Crossings/Geometry/Basic.lean#L60) · [`Geometry.Window.Saving`](lean/Crossings/Orbit/Piece.lean#L53) · [`Geometry.Window.oddMass`](lean/Crossings/Orbit/Discount.lean#L16)

<a id="r4-4"></a>

### Corollary 4.4 · Independent times under an endpoint condition

[`cor:shorttime`](paper/main.tex#L1450) · [Audit](lean/Statements.lean#L471)

`independent_times_endpoint` constructs the window from lengths tending to infinity, positive starts and the two endpoint bounds. For zero scaled minimum, `times_zero_min` gives $\theta\le(\gamma-1)\log(3)\,|\mathrm{times}|$. Thus the terminal bound $(\gamma-1)\epsilon J$ in bits suffices. For positive minimum, `times_bound` uses the starting bound. The set of times is specified by the positive-measure classes and is independent of the parameters. It lies in $(0,1)$, has measure at least $\epsilon/\gamma$ and supports a single Cantor selection for every fixed list. Positive slack is essential to that last conclusion. The unconditional result `zero_slack` starts at $2^J-1$ and establishes failure already at arity one.

**ST and NP** [`Geometry.Window.independent_times_endpoint`](lean/Crossings/Applications/Endpoint.lean#L48) · [`Geometry.Window.independent_times`](lean/Crossings/Applications/Windows.lean#L88) · [`Geometry.Window.time_result`](lean/Crossings/Applications/Last.lean#L56)

**No external input** [`Geometry.Boundary.zero_slack`](lean/Crossings/PrescriptionBridge/Boundary.lean#L163)

**Proof details** [`Geometry.Window.time_event`](lean/Crossings/Orbit/Packing.lean#L104) · [`Geometry.Window.time_crossings`](lean/Crossings/Geometry/Crossing.lean#L116) · [`Geometry.Window.algClass_time_null`](lean/Crossings/Orbit/Corollaries.lean#L269) · [`Geometry.Window.exceptional_outside`](lean/Crossings/Orbit/Corollaries.lean#L273) · [`Geometry.cover_packed`](lean/Crossings/Geometry/Cover.lean#L216) · [`Geometry.Boundary.no_cantor`](lean/Crossings/PrescriptionBridge/Boundary.lean#L109) · [`Geometry.Window.endpoint_mass`](lean/Crossings/Applications/Endpoint.lean#L17)

**Definitions** [`Geometry.times`](lean/Crossings/Geometry/TimeClass.lean#L21) · [`Geometry.discarded`](lean/Crossings/Geometry/TimeClass.lean#L18) · [`Geometry.Window.TimeCrossings`](lean/Crossings/Geometry/Crossing.lean#L109) · [`Finite.size`](lean/Crossings/Finite/Testing.lean#L19) · [`Geometry.Boundary.OddWindow`](lean/Crossings/PrescriptionBridge/Boundary.lean#L17)

<a id="r5-1"></a>

### Proposition 5.1 · Separation at specified dates

[`prop:shortpower`](paper/main.tex#L1566) · [Audit](lean/Statements.lean#L501)

The input polynomial is an actual `MvPolynomial (Fin k) ℚ`, with its total degree, finite support and coefficient heights. The separation condition is imposed only between distinct nonconstant monomials. The threshold and the height allowance precede the start, the dates, the polynomial and the integer target. The maximum is over the support together with the absolute target. The dates are not truncated at $N$.

The proof specializes the entire nonconstant part at the comparison units. The constant term is negligible at the minimal real weight. Exactly one coefficient at that weight is needed for the contradiction by normalized trace. The two-adic weights separate the nonconstant monomials. This proves the finite lower bound using ST alone, including the case of exact equality with the target as a proposed counterexample.

**ST alone** [`Specified.specified_dates`](lean/Crossings/Applications/Specified.lean#L112)

**Proof details** [`Specified.separated_value`](lean/Crossings/Applications/Specified.lean#L75) · [`Specified.fixed_support`](lean/Crossings/Applications/Polynomials.lean#L47) · [`Specified.specialize_poly`](lean/Crossings/Applications/Polynomials.lean#L89) · [`Specified.target_algebraic`](lean/Crossings/Applications/Polynomials.lean#L125) · [`Arithmetic.Scale.absorb`](lean/Crossings/Orbit/Absorption.lean#L49) · [`Specified.interior_window`](lean/Crossings/Applications/Separation.lean#L106) · [`Specified.distinct_weights`](lean/Crossings/Applications/Separation.lean#L155) · [`Specified.negative_mono`](lean/Crossings/Applications/Separation.lean#L183) · [`Geometry.Window.power_comparison`](lean/Crossings/Orbit/Approx.lean#L27) · [`Gap.Data.strict_polynomial`](lean/Crossings/Gap/Strict.lean#L97) · [`Gap.Data.no_approximation`](lean/Crossings/Gap/Separation.lean#L81)

**Definitions** [`Specified.Poly`](lean/Crossings/Applications/Polynomials.lean#L20) · [`Specified.Nonconstant`](lean/Crossings/Applications/Polynomials.lean#L34) · [`Specified.Near`](lean/Crossings/Applications/Polynomials.lean#L38) · [`Specified.Interior`](lean/Crossings/Applications/Polynomials.lean#L41) · [`Specified.Separated`](lean/Crossings/Applications/Polynomials.lean#L30) · [`Specified.Low`](lean/Crossings/Applications/Polynomials.lean#L36) · [`Specified.Target`](lean/Crossings/Applications/Polynomials.lean#L44) · [`Specified.atDates`](lean/Crossings/Applications/Polynomials.lean#L28) · [`Specified.mono`](lean/Crossings/Applications/Polynomials.lean#L22) · [`Specified.weight`](lean/Crossings/Applications/Polynomials.lean#L25)

<a id="r5-2"></a>

### Theorem 5.2 · Sampling with individual height scales

[`th:shortcycles`](paper/main.tex#L1642) · [Audit](lean/Statements.lean#L538)

The limits use the infimum over common parameters. `share_vector` proves that this infimum is attained on actual parameter vectors. The starting height divided by the length tends to zero, and positivity and distinctness of the input states are eventual. The nonnegative tolerances tend to zero at arbitrary rates. The sample in `sample_between` can vary with the window. It is any subset of the input dates containing the dates with odd input and odd successor. This required set includes the final input when it and the output are odd.

The moving-scale proof uses the compact set of possible limits of failing positions and covers it by intervals joining points in the same class, controlling mass outside these intervals by finite estimates. In the reciprocal-height clock it takes a cheapest cut in each full strip. At the first zero when replacing entries of a grid witness, all earlier changes are affordable at the current scale. The auxiliary $(n,x,s)$ triples have a nonnegative integer state and rational coordinates before and after a change. All parameter factors of a one-position test belong to the current list, except for padding by ones. The augmented list includes the grid values and all three original coordinates at every other position. Its length is bounded before taking limits. This yields a common set for all such samples.

`primitive_cycles` uses the actual minimal period and a starting minimum. The proof derives a sublinear minimum from the prime-product gap. `few_described` gives the bound for descriptions with signed unit coefficients. `cycle_criterion` gives the equivalence with finiteness of the set of cycle minima. The results leave the existence of unbounded periods open.

**ST and NP** [`Finite.moving_scales`](lean/Crossings/Applications/Clocks.lean#L31) · [`Finite.sample_between`](lean/Crossings/Applications/Clocks.lean#L23) · [`Finite.primitive_cycles`](lean/Crossings/Applications/Clocks.lean#L66) · [`Finite.few_described`](lean/Crossings/Applications/Clocks.lean#L82) · [`Finite.cycle_criterion`](lean/Crossings/Applications/Clocks.lean#L90) · [`Geometry.Window.pointLaw`](lean/Crossings/Applications/Last.lean#L79)

**ST alone** [`Arithmetic.cycle_gap`](lean/Crossings/Applications/ProductGap.lean#L39)

**Proof details** [`Finite.marker_detect`](lean/Crossings/Finite/Marker.lean#L141) · [`Finite.Test.grid_witness`](lean/Crossings/Finite/Witness.lean#L69) · [`Finite.Independent.not_mark`](lean/Crossings/Finite/MarkerField.lean#L214) · [`Finite.PointLaw.not_mark`](lean/Crossings/Finite/MarkerField.lean#L242) · [`Finite.Gradual.cut`](lean/Crossings/Finite/Shell.lean#L109) · [`Finite.PointLaw.survivors`](lean/Crossings/Finite/Payment.lean#L260) · [`Finite.PointLaw.select`](lean/Crossings/Finite/Tuples.lean#L260) · [`Finite.Projects.count`](lean/Crossings/Finite/Tuples.lean#L208) · [`Finite.DistinctWindows.odd_limit`](lean/Crossings/Finite/Balance.lean#L267) · [`Finite.ProductGap.cycles`](lean/Crossings/Finite/Cycles.lean#L95) · [`Finite.finite_linear_cover`](lean/Crossings/Finite/Criterion.lean#L158) · [`Finite.share_vector`](lean/Crossings/Finite/Encoding.lean#L238)

**Definitions** [`Finite.DistinctWindows`](lean/Crossings/Finite/Balance.lean#L212) · [`Finite.scaledCount`](lean/Crossings/Finite/Observation.lean#L117) · [`Finite.share`](lean/Crossings/Finite/Fraction.lean#L19) · [`Finite.shortcutShare`](lean/Crossings/Finite/Fraction.lean#L71) · [`Finite.allShare`](lean/Crossings/Finite/Fraction.lean#L74) · [`Finite.oddShare`](lean/Crossings/Finite/Fraction.lean#L77) · [`Finite.odds`](lean/Crossings/Finite/Balance.lean#L16) · [`Finite.runs`](lean/Crossings/Finite/Balance.lean#L17) · [`Finite.Jump`](lean/Crossings/Finite/Prefix.lean#L111) · [`Finite.Fixed`](lean/Crossings/Finite/Marker.lean#L49) · [`Finite.Probe`](lean/Crossings/Finite/Marker.lean#L58) · [`Finite.Mark`](lean/Crossings/Finite/Marker.lean#L72) · [`Finite.MinCycle`](lean/Crossings/Finite/Cycles.lean#L16) · [`Finite.Described`](lean/Crossings/Finite/Criterion.lean#L42) · [`Finite.descriptions`](lean/Crossings/Finite/Criterion.lean#L47) · [`Finite.PointLaw`](lean/Crossings/Finite/PointLaw.lean#L19) · [`Finite.ProductGap`](lean/Crossings/Finite/PointLaw.lean#L30)

<a id="r5-3"></a>

### Corollary 5.3 · All last crossings and their enlargements

[`cor:shortrecords`](paper/main.tex#L1838) · [Audit](lean/Statements.lean#L596)

`records` uses the strict inequality against the next suffix minimum, with the output included. `record_iff` proves that these dates are exactly the last crossings at attained or intermediate real bit levels below the endpoint. `enlarged_records` allows any enlargement satisfying the near-minimum condition and injectivity on that set. The bound holds for every sufficiently small nonnegative tolerance, with one common length threshold. There is no injectivity hypothesis on the rest of the trajectory. The proof uses the telescoping suffix increments as weights. In the separate fixed-start observation, `open_criterion` is unconditional and refers to an integer in the open interval of bit heights. It tests no polynomial.

**ST and NP** [`Finite.all_records`](lean/Crossings/Applications/Clocks.lean#L96) · [`Finite.enlarged_records`](lean/Crossings/Applications/Clocks.lean#L41)

**No external input** [`Finite.open_criterion`](lean/Crossings/Finite/Criterion.lean#L32)

**Proof details** [`Finite.record_iff`](lean/Crossings/Finite/Suffix.lean#L108) · [`Finite.records_enlarged`](lean/Crossings/Finite/Records.lean#L101) · [`Finite.Enlarged.start`](lean/Crossings/Finite/Records.lean#L115) · [`Finite.suffix_mass`](lean/Crossings/Finite/Suffix.lean#L152) · [`Finite.PointLaw.records_bound`](lean/Crossings/Finite/Records.lean#L169) · [`Finite.frequency_open`](lean/Crossings/Finite/Criterion.lean#L18) · [`Frequency.criterion`](lean/Crossings/Frequency.lean#L191)

**Definitions** [`Finite.trough`](lean/Crossings/Finite/Suffix.lean#L17) · [`Finite.Record`](lean/Crossings/Finite/Suffix.lean#L19) · [`Finite.records`](lean/Crossings/Finite/Suffix.lean#L21) · [`Finite.Near`](lean/Crossings/Finite/Suffix.lean#L23) · [`Finite.Enlarged`](lean/Crossings/Finite/Records.lean#L95) · [`Finite.RecordsBound`](lean/Crossings/Finite/Records.lean#L132) · [`Finite.openAverage`](lean/Crossings/Finite/Criterion.lean#L28)

<a id="r5-4"></a>

### Corollary 5.4 · Three clocks on the same trajectory

[`cor:clocks`](paper/main.tex#L1941) · [Audit](lean/Statements.lean#L626)

The ordinary orbit uses one inserted input after each odd shortcut input. Lean proves that projection to the shortcut orbit and the attached positions gives precisely the ordinary iterates. The allowance uses the actual ordinary input height. The proof bounds the cost of each move using the height at its shortcut projection. The three robust fractions minimize over the parameter list separately. `three_clocks` gives the three simultaneous inequalities with an arbitrary positive slack, eventually. The tradeoff has slack proportional to $N$. The other two inequalities have absolute slack. `terminal_clocks` specializes the bounds when the output height is sublinear. The roots are real $k$-th roots. The decimals in the text give the first digits of the exact expressions.

**ST and NP** [`Finite.three_clocks`](lean/Crossings/Applications/Clocks.lean#L48) · [`Finite.terminal_clocks`](lean/Crossings/Applications/Clocks.lean#L55)

**Proof details** [`Finite.ordinary_n`](lean/Crossings/Finite/Ordinary.lean#L132) · [`Finite.ordinary_at`](lean/Crossings/Finite/Ordinary.lean#L107) · [`Finite.ordinary_after`](lean/Crossings/Finite/Ordinary.lean#L110) · [`Finite.Selection.clocks`](lean/Crossings/Finite/Trade.lean#L96) · [`Finite.DistinctWindows.limit_max`](lean/Crossings/Finite/Trade.lean#L116) · [`Finite.DistinctWindows.limit_ordinary`](lean/Crossings/Finite/Trade.lean#L138)

**Definitions** [`Finite.ordinaryStep`](lean/Crossings/Finite/Ordinary.lean#L17) · [`Finite.offset`](lean/Crossings/Finite/Ordinary.lean#L20) · [`Finite.project`](lean/Crossings/Finite/Ordinary.lean#L38) · [`Finite.attached`](lean/Crossings/Finite/Prefix.lean#L156) · [`Finite.ordinary`](lean/Crossings/Finite/Ordinary.lean#L103) · [`Finite.ordinaryShare`](lean/Crossings/Finite/Fraction.lean#L80) · [`Finite.root`](lean/Crossings/Finite/Fraction.lean#L46) · [`Finite.maximumShare`](lean/Crossings/Finite/Trade.lean#L30) · [`Finite.maxBound`](lean/Crossings/Finite/Trade.lean#L33) · [`Finite.ordinaryBound`](lean/Crossings/Finite/Trade.lean#L35) · [`Finite.ThreeClocks`](lean/Crossings/Finite/Trade.lean#L38)

<a id="r6-1"></a>

### Theorem 6.1 · Recovering the surviving measure from finite counts

[`th:exact`](paper/main.tex#L2028) · [Audit](lean/Statements.lean#L656)

For each finite window `vector_min` gives the minimum over vectors in $\mathbb C^s$. The three modes use both tests with bracketing, only state tests with bracketing, or only state tests at exact crossings. All keep the coefficient bound $\beta N$. The denominator is $N^k$. `Mode.F_lim` gives the ultralimit for the sequence, and `Mode.inner_lim` gives the right limit at zero tolerance. `optimal_windows` obtains a single window profile for all choices and gives the increasing-parameter limit. The endpoint limits are given in bits, so the measure in natural-log units is divided by $\log 2$ before taking the $k$-th power.

**Fixed parameter count.** `component_bounds` accepts any family of at most $s$ connected measurable sets contained in the removed part of the band. For the paper take the selected open components. One rational sequence per set suffices. `component_exact` gives equality when the union covers the entire removed part. This includes the empty family.

**Increasing tuple length.** The two blocked coordinates in `FullFormat.bad_collision` yield a four-term state test without any parameter. The auxiliary list labelling blocked levels is independent of the actual test list, which can be empty. `weighted_tuples` bounds the weight of all qualifying tuples. `Mode.arity_bound` obtains a multiplicative factor independent of $k$ and $s$. In `arity_limit` the function `p` specifies any finite budget $s_k$ for each $k$. The full statement about vector minima and the rational word condition is checked again in `ArticleChecks.arity_vectors`.

**Order of limits.** `Mode.centre_min` works for every radius $L$ with $L\log 4\le\beta N$ and $s(2L+1)\ge N$. For $s\beta\ge\log 4$, `Mode.budget_zero` gives a zero minimum. For $(k-1)\beta\ge\log 3$, `Mode.arity_zero_three` proves the count is zero for every parameter set, even with an empty prime table. The proof chooses two nearby dates, bounds the integer intercept by $3^\Delta-2^\Delta$ and uses a degree-one test with at most three terms. The exact dates are among the allowed choices in all three modes. `ArticleChecks.positive_three` checks the assertion for complex vectors. The results `Mode.reverse_limits` and `Mode.reverse_arity_limits_three` give the two zero limits at fixed positive tolerance. The earlier four-term proof via block centers is also included. All these upper bounds use neither input. The lower estimate uses both.

**ST and NP** [`Finite.optimal_windows`](lean/Crossings/Applications/Windows.lean#L106) · [`Finite.optimal_count`](lean/Crossings/Applications/FiniteResults.lean#L44) · [`Finite.component_bounds`](lean/Crossings/Applications/Components.lean#L62) · [`Finite.component_exact`](lean/Crossings/Applications/Components.lean#L77) · [`Finite.arity_limit`](lean/Crossings/Applications/Arity.lean#L97)

**No external input** [`Finite.Mode.component_upper`](lean/Crossings/Applications/Components.lean#L29) · [`Finite.Mode.centre_min`](lean/Crossings/Applications/ParameterBudget.lean#L48) · [`Finite.Mode.budget_zero`](lean/Crossings/Applications/ParameterBudget.lean#L79) · [`Finite.Mode.reverse_limits`](lean/Crossings/Applications/ParameterBudget.lean#L89) · [`Finite.Mode.arity_zero`](lean/Crossings/Applications/Arity.lean#L132) · [`Finite.Mode.reverse_arity`](lean/Crossings/Applications/Arity.lean#L148)

**Proof details** [`Finite.Mode.vector_min`](lean/Crossings/Finite/Encoding.lean#L223) · [`Finite.Mode.F_lim`](lean/Crossings/Finite/Minimum.lean#L140) · [`Finite.Mode.sandwich`](lean/Crossings/Finite/Minimum.lean#L86) · [`Finite.Mode.inner_lim`](lean/Crossings/Finite/Minimum.lean#L162) · [`Finite.Mode.outer_lim`](lean/Crossings/Finite/Minimum.lean#L189) · [`Finite.Mode.inner_lower`](lean/Crossings/Finite/Minimax.lean#L116) · [`Finite.Mode.outer_upper`](lean/Crossings/Finite/Minimax.lean#L133) · [`Finite.Common.finite_list`](lean/Crossings/Finite/Minimax.lean#L33) · [`Finite.Mode.minimax`](lean/Crossings/Finite/Minimax.lean#L172) · [`Finite.component_list`](lean/Crossings/Applications/Components.lean#L16) · [`Finite.FullFormat.four_terms`](lean/Crossings/Finite/Collision.lean#L17) · [`Finite.FullFormat.bad_collision`](lean/Crossings/Finite/Collision.lean#L63) · [`Finite.exactCount_few`](lean/Crossings/Finite/Collision.lean#L79) · [`Finite.weighted_tuples`](lean/Crossings/Finite/Weights.lean#L13) · [`Finite.Mode.weighted_bound`](lean/Crossings/Applications/Arity.lean#L17) · [`Finite.Mode.weighted_inner`](lean/Crossings/Applications/Arity.lean#L33) · [`Finite.Mode.arity_bound`](lean/Crossings/Applications/Arity.lean#L62) · [`Finite.cover_by_centres`](lean/Crossings/Applications/ParameterBudget.lean#L16) · [`Finite.radius_exists`](lean/Crossings/Applications/ParameterBudget.lean#L59)

**Definitions** [`Finite.FullFormat`](lean/Crossings/Finite/Linear.lean#L17) · [`Finite.best`](lean/Crossings/Finite/Minimum.lean#L19) · [`Finite.Mode`](lean/Crossings/Finite/Minimum.lean#L66) · [`Finite.StateLevels`](lean/Crossings/Finite/Minimum.lean#L35) · [`Finite.Exact`](lean/Crossings/Finite/Observation.lean#L73) · [`Finite.Mode.count`](lean/Crossings/Finite/Minimum.lean#L71) · [`Finite.Mode.rate`](lean/Crossings/Finite/Minimum.lean#L109) · [`Finite.Mode.F`](lean/Crossings/Finite/Minimum.lean#L127) · [`Finite.Mode.inner`](lean/Crossings/Finite/Minimum.lean#L131) · [`Finite.Ends`](lean/Crossings/Finite/Testing.lean#L174)

**No external input** [`Finite.Mode.arity_zero_three`](lean/Crossings/Sharp/Positive.lean#L138) · [`Finite.Mode.arity_F_zero_three`](lean/Crossings/Sharp/Positive.lean#L176) · [`Finite.Mode.reverse_arity_three`](lean/Crossings/Sharp/Positive.lean#L187) · [`Finite.Mode.reverse_arity_limits_three`](lean/Crossings/Sharp/Positive.lean#L199)

**Proof details** [`Finite.intercept_add_two_pow_le`](lean/Crossings/Sharp/Positive.lean#L17) · [`Finite.three_term_test`](lean/Crossings/Sharp/Positive.lean#L40) · [`Finite.bad_of_short_gap`](lean/Crossings/Sharp/Positive.lean#L79) · [`Finite.short_date_gap`](lean/Crossings/Sharp/Positive.lean#L111) · [`Finite.Mode.arity_best_zero_three`](lean/Crossings/Sharp/Positive.lean#L164)

<a id="r6-2"></a>

### Corollary 6.2 · Testing a parity word and the endpoint

[`cor:speed`](paper/main.tex#L2202) · [Audit](lean/Statements.lean#L747)

The two positive tolerances can be equal. The word hypothesis is applied only to subwords having a rational input and output below the stated logarithmic bound. Both odd-power refinements and the endpoint with no loss of length have separate declarations. For an exact decision the caller supplies the integer cap. `checkWord_iff` identifies the result at the floor of the exponential bound, including equality. `word_examples` verifies two thresholds for 011 and a solvable instance for 111 by kernel reduction. These finite decisions require neither external theorem.

**ST and NP** [`Finite.parity_bound`](lean/Crossings/Applications/FiniteResults.lean#L56) · [`Finite.parity_bounded`](lean/Crossings/Applications/FiniteResults.lean#L62) · [`Finite.parity_shifted`](lean/Crossings/Applications/FiniteResults.lean#L69) · [`Finite.parity_endpoint`](lean/Crossings/Applications/FiniteResults.lean#L76)

**No external input** [`Finite.checkWord_iff`](lean/Crossings/Finite/RunSpeed.lean#L35) · [`Finite.word_examples`](lean/Crossings/Applications/WordTest.lean#L10)

**Proof details** [`Finite.Lawful.speed`](lean/Crossings/Finite/Laws.lean#L133) · [`Finite.DiscountLaw.speed`](lean/Crossings/Finite/Laws.lean#L220) · [`Finite.run_speed`](lean/Crossings/Finite/RunSpeed.lean#L94) · [`Finite.run_two`](lean/Crossings/Finite/RunSpeed.lean#L101) · [`Finite.Lawful.short_runs`](lean/Crossings/Finite/RunSpeed.lean#L106) · [`Finite.DiscountLaw.short_runs`](lean/Crossings/Finite/RunSpeed.lean#L117) · [`Finite.DiscountLaw.full`](lean/Crossings/Finite/RunSpeed.lean#L133)

**Definitions** [`Finite.SmallWord`](lean/Crossings/Finite/Speed.lean#L22) · [`Finite.WordBound`](lean/Crossings/Finite/Speed.lean#L40) · [`Finite.NoLong`](lean/Crossings/Finite/Speed.lean#L49) · [`Finite.speedHyp`](lean/Crossings/Finite/Speed.lean#L128) · [`Finite.startWords`](lean/Crossings/Finite/Laws.lean#L185) · [`Finite.RunBound`](lean/Crossings/Finite/RunSpeed.lean#L48) · [`Finite.ShortRuns`](lean/Crossings/Finite/RunSpeed.lean#L51) · [`Finite.inputs`](lean/Crossings/Finite/RunSpeed.lean#L18) · [`Finite.output`](lean/Crossings/Finite/RunSpeed.lean#L22) · [`Finite.checkWord`](lean/Crossings/Finite/RunSpeed.lean#L26)

<a id="r6-3"></a>

### Proposition 6.3 · Random prefixes with positive drift

[`prop:random`](paper/main.tex#L2254) · [Audit](lean/Statements.lean#L786)

The bits are independent under a probability measure with the same odd probability $1/\gamma<p<1$. The full-measure event is chosen before the test format, parameter bound and tolerance sequence. The representative is the unique start in the dyadic interval, with the prescribed first $N$ parities. The limit of the fraction uses the number of integer levels in the open band raised to $k$. The proof bounds the product of two output denominators to determine a common prefix of length $\lfloor L/2\rfloor$. The strong law and the summable-event argument are proved or invoked from Mathlib within Lean. The final count applies the finite parity estimate.

**ST and NP** [`Finite.random_prefixes`](lean/Crossings/Applications/FiniteResults.lean#L82)

**No external input** [`Finite.representative_unique`](lean/Crossings/Finite/Random.lean#L23)

**Proof details** [`Finite.common_prefix`](lean/Crossings/Finite/Small.lean#L87) · [`Finite.small_prefix`](lean/Crossings/Finite/Small.lean#L138) · [`Finite.Bernoulli.avoid`](lean/Crossings/Finite/Bernoulli.lean#L145) · [`Finite.Bernoulli.typical`](lean/Crossings/Finite/Bernoulli.lean#L183) · [`Finite.Representative.error`](lean/Crossings/Finite/Random.lean#L47) · [`Finite.random_rise`](lean/Crossings/Finite/Random.lean#L91) · [`Finite.typical_fraction`](lean/Crossings/Finite/Random.lean#L200)

**Definitions** [`Finite.Bernoulli`](lean/Crossings/Finite/Bernoulli.lean#L20) · [`Finite.Representative`](lean/Crossings/Finite/Random.lean#L20) · [`Finite.AvoidsLong`](lean/Crossings/Finite/Bernoulli.lean#L158) · [`Finite.bandLevels`](lean/Crossings/Finite/Random.lean#L114) · [`Finite.worstLevels`](lean/Crossings/Finite/Random.lean#L142) · [`Finite.rise`](lean/Crossings/Finite/Random.lean#L65)

<a id="r6-4"></a>

### Theorem 6.4 · Prescription by aligned parity blocks

[`th:prescribe`](paper/main.tex#L2301) · [Audit](lean/Statements.lean#L813)

The input is a subset of the open unit interval closed in its relative topology. The construction uses its closure in the line for the cell tests. `theorem_6_4` gives lengths $l4^n$, one sequence of integer starts, existence of the corresponding windows for every nonprincipal ultrafilter, and the required survivor equality for every such window. `construction` adds uniqueness of each finite realization, the exact complement and the arithmetic test for intervals. The crossing dates are the actual last sublevel dates. No alignment of the dates with block boundaries is assumed.

The subsequent fraction assertion is separate from the numbered result. The lower bound in `initial_segment_limit` and `fraction_limit` uses ST and NP through the finite sampling theorem. The one-parameter minimum divided by the number of ordered level tuples tends to $z^k$ for all three modes, with either of the stated allowance conditions. `one_shared` recovers the minimum over singleton lists. `empty_at_zero` proves the special zero case without either input. The all-odd obstruction to a better two-endpoint coefficient is also unconditional.

`three_limit` specializes the ordinary one-parameter limit to $N=3\cdot4^n$, degree one, three terms and primes $\{2,3,5,7\}$. The phases of the background word $011$ are $-10,-5,-7$. This list is minimal among lists containing 2 and 3 that support those phases. The result allows every eventually nonnegative tolerance tending to zero, including the constant zero sequence.

**ST and NP** [`Tail.initial_segment_limit`](lean/Crossings/Tail/Limit.lean#L120) · [`Tail.fraction_limit`](lean/Crossings/Tail/Limit.lean#L106) · [`Tail.three_limit`](lean/Crossings/Tail/Example.lean#L69)

**No external input** [`PrescriptionBridge.theorem_6_4`](lean/Crossings/PrescriptionBridge/Main.lean#L104) · [`PrescriptionBridge.construction`](lean/Crossings/PrescriptionBridge/Construction.lean#L154) · [`PrescriptionBridge.initial_segment`](lean/Crossings/PrescriptionBridge/Initial.lean#L88) · [`Tail.all_odd_sharpness`](lean/Crossings/Tail/AllOdd.lean#L97) · [`Tail.three_phases`](lean/Crossings/Tail/Example.lean#L15) · [`Tail.three_primes_minimal`](lean/Crossings/Tail/Example.lean#L55)

**Proof details** [`PrescriptionBridge.date_eq`](lean/Crossings/PrescriptionBridge/Shadow.lean#L17) · [`PrescriptionBridge.shadow_iff`](lean/Crossings/PrescriptionBridge/Shadow.lean#L59) · [`PrescriptionBridge.Realized.exact`](lean/Crossings/PrescriptionBridge/Main.lean#L72) · [`PrescriptionBridge.affine`](lean/Crossings/PrescriptionBridge/Affine.lean#L51) · [`PrescriptionBridge.inverse`](lean/Crossings/PrescriptionBridge/Affine.lean#L100) · [`PrescriptionBridge.no_jumps`](lean/Crossings/PrescriptionBridge/Affine.lean#L108) · [`PrescriptionBridge.Exact.removed`](lean/Crossings/PrescriptionBridge/Construction.lean#L119) · [`PrescriptionBridge.Initial.fraction`](lean/Crossings/PrescriptionBridge/Construction.lean#L109) · [`PrescriptionBridge.tail_blocks`](lean/Crossings/PrescriptionBridge/Initial.lean#L31) · [`Tail.one_shared`](lean/Crossings/Tail/Limit.lean#L28) · [`Tail.full_at_one`](lean/Crossings/Tail/Limit.lean#L137) · [`Tail.empty_at_zero`](lean/Crossings/Tail/Limit.lean#L190) · [`Tail.all_odd_count`](lean/Crossings/Tail/AllOdd.lean#L75) · [`Tail.three_full`](lean/Crossings/Tail/Example.lean#L27) · [`Tail.three_support`](lean/Crossings/Tail/Example.lean#L32)

**Definitions** [`PrescriptionBridge.Orbit`](lean/Crossings/PrescriptionBridge/Data.lean#L13) · [`PrescriptionBridge.Realized`](lean/Crossings/PrescriptionBridge/Data.lean#L16) · [`PrescriptionBridge.Exact`](lean/Crossings/PrescriptionBridge/Data.lean#L24) · [`PrescriptionBridge.Initial`](lean/Crossings/PrescriptionBridge/Data.lean#L38) · [`Tail.Periodic`](lean/Crossings/Tail/Periodic.lean#L45) · [`Tail.PhaseSupport`](lean/Crossings/Tail/Periodic.lean#L89) · [`Tail.fraction`](lean/Crossings/Tail/Grid.lean#L22) · [`Tail.threeFormat`](lean/Crossings/Tail/Example.lean#L22)

<a id="r6-5"></a>

### Lemma 6.5 · The finite block test

[`lem:det`](paper/main.tex#L2362) · [Audit](lean/Statements.lean#L872)

`Realized.block_test` gives the two eventual alternatives before choosing an ultrafilter. The integer shifts in the recurrence are those of the actual orbit. Only input numerators need the stated bound. A repeated block string forces equality of the two numerators and continuation of the agreement. The two cases in the proof allow isolated surviving points and closed sets of measure zero.

The finite height error $2l+2$ and the parity count are part of `Realized`. `construction` in the preceding entry supplies such a realization from the hypotheses on $l,m,F$. `shadow_iff_height` identifies the simultaneous small rational bounds at each fixed depth offset with the normalized height limit. The common denominators are obtained by propagation from both ends through strictly interior blocks.

**No external input** [`PrescriptionBridge.Realized.block_test`](lean/Crossings/PrescriptionBridge/Construction.lean#L66) · [`PrescriptionBridge.Realized.block_test_iff`](lean/Crossings/PrescriptionBridge/Construction.lean#L85) · [`PrescriptionBridge.three_blocks`](lean/Crossings/PrescriptionBridge/Construction.lean#L97)

**Proof details** [`PrescriptionBridge.Realized.unique`](lean/Crossings/PrescriptionBridge/Construction.lean#L15) · [`PrescriptionBridge.Realized.test_eq`](lean/Crossings/PrescriptionBridge/Construction.lean#L51) · [`last_crossings_prescribed`](lean/Crossings/ClosedSets.lean#L82) · [`prescription_relative`](lean/Crossings/Normalization.lean#L72) · [`shadow_iff_height`](lean/Crossings/Normalization.lean#L61) · [`integer_prescription`](lean/Crossings/Profiles.lean#L69)

**Definitions** [`PrescriptionBridge.Test`](lean/Crossings/PrescriptionBridge/Construction.lean#L41) · [`block`](lean/Crossings/Realization.lean#L90) · [`schedule`](lean/Crossings/Prescription.lean#L19) · [`duration`](lean/Crossings/Dates.lean#L12) · [`level`](lean/Crossings/ClosedSets.lean#L77)

<a id="r6-6"></a>

### Theorem 6.6 · Three terms without parameters

[`th:three`](paper/main.tex#L2542) · [Audit](lean/Statements.lean#L898)

Fix the finite prime table containing $2$ and $3$. Choose a prime $\ell>3$ outside it. For $m=3n$, `spanN` is $2m$ and `start` is $2^m((2\ell)^m-10)$. The band extends from the actual bit height at time $m$ to the final bit height. The formulas hold for $n>0$ and the ultrafilter ignores index zero. `suffix_formula` computes suffix states and odd-step counts. The definitions of the prefix coordinates, together with `suffix` and `phase`, give the two affine identities. `no_survivors` proves emptiness in the open band using the phases $-10,-5,-7$. All degrees, arities, modes and term bounds up to three use the same windows.

**Two tests.** For almost every tuple, the normalized dates together with $1$ are linearly independent over the rationals. The two-adic weights then separate monomials in each of two families. In `state_pass` the outside prime separates the constant terms after translating the states by their phases. ST handles the unrestricted prime powers. For `pair_pass` one or two coordinate minima single out a term among two or three distinct monomials. After factoring out common powers, setting precisely the selected linear forms to zero isolates that term. This argument uses neither external input.

**Counting.** `inner_eq_width` turns passage of all tests at typical tuples for each vanishing tolerance sequence into the full normalized count. `three_term_count` works for any such outside prime. `three_term_counterexample` includes the prime choice and the root limit. `ArticleChecks.failure_at_three` uses the actual count with the empty parameter set. For each mode and prime table, `Recovers` quantifies over every admissible sequence of windows. The implication `necessary` uses ST alone. Combining it with the forward estimate of Theorem 6.1 gives `recovery_iff` for every fixed positive degree bound. `ArticleChecks.four_exactly` unfolds `Recovers` using `Mode.inner` at budget zero. `Mode.vector_min` identifies the finite minima with minima over complex vectors.

**One common parameter.** `one_parameter_finite` uses the singleton containing $2^{2m}\ell^m$. Each exact crossing in the band is an odd input in the suffix. Only the phases $-5$ and $-7$ are possible, so the coefficient height is at most $\log 7$. At $\beta N\ge\log 7$ the count is zero for every positive arity in every mode. `one_parameter_zero` gives the limit without either external input. `ArticleChecks.one_parameter_contrast` checks the two limiting counts with the very same windows and three-term format.

**ST alone** [`Sharp.three_term_counterexample`](lean/Crossings/Sharp/Limit.lean#L57) · [`Sharp.three_term_count`](lean/Crossings/Sharp/Limit.lean#L41) · [`Sharp.state_pass`](lean/Crossings/Sharp/State.lean#L77) · [`Sharp.necessary`](lean/Crossings/Sharp/Limit.lean#L98)

**ST and NP** [`Sharp.recovery_iff`](lean/Crossings/Sharp/Limit.lean#L111)

**No external input** [`Sharp.pair_pass`](lean/Crossings/Sharp/PairPass.lean#L20) · [`Sharp.no_survivors`](lean/Crossings/Sharp/Affine.lean#L115) · [`Sharp.generic_weights`](lean/Crossings/Sharp/Generic.lean#L62) · [`Sharp.suffix_formula`](lean/Crossings/Sharp/WordSuffix.lean#L65) · [`Sharp.inner_eq_width`](lean/Crossings/Sharp/Count.lean#L120) · [`Sharp.one_parameter_finite`](lean/Crossings/Sharp/Limit.lean#L136) · [`Sharp.one_parameter_zero`](lean/Crossings/Sharp/Limit.lean#L177)

**Proof details** [`Sharp.outside_prime`](lean/Crossings/Sharp/Limit.lean#L31) · [`Sharp.width_pos`](lean/Crossings/Sharp/WordEnds.lean#L16) · [`Sharp.width_eq`](lean/Crossings/Sharp/Limit.lean#L37) · [`Sharp.start_bound`](lean/Crossings/Sharp/WordEnds.lean#L79) · [`Sharp.valid_band`](lean/Crossings/Sharp/WordSuffix.lean#L116) · [`Sharp.spanN_tendsto`](lean/Crossings/Sharp/WordEnds.lean#L23) · [`Sharp.lo_tendsto`](lean/Crossings/Sharp/WordEnds.lean#L91) · [`Sharp.hi_tendsto`](lean/Crossings/Sharp/WordEnds.lean#L104) · [`Sharp.suffix`](lean/Crossings/Sharp/WordSuffix.lean#L96) · [`Sharp.phase`](lean/Crossings/Sharp/Affine.lean#L50) · [`Sharp.crossing_late`](lean/Crossings/Sharp/Affine.lean#L105) · [`Sharp.intercept_two`](lean/Crossings/Sharp/Affine.lean#L37) · [`Sharp.moving_two`](lean/Crossings/Sharp/Weights.lean#L77) · [`Sharp.moving_prime`](lean/Crossings/Sharp/Weights.lean#L85) · [`Sharp.ai_of_weight`](lean/Crossings/Sharp/StateAI.lean#L57) · [`Sharp.bad_lift`](lean/Crossings/Sharp/StateLift.lean#L30) · [`Sharp.one_not_offClass`](lean/Crossings/Sharp/StateProjection.lean#L20) · [`Sharp.positive_offClass`](lean/Crossings/Sharp/StateProjection.lean#L67) · [`Sharp.translated_remainder`](lean/Crossings/Sharp/StateExpansion.lean#L34) · [`Sharp.three_ratios`](lean/Crossings/Sharp/State.lean#L22) · [`Sharp.Pair.isolate`](lean/Crossings/Sharp/PairIsolation.lean#L20) · [`Sharp.Pair.zeros`](lean/Crossings/Sharp/PairForms.lean#L41) · [`Sharp.Pair.three_terms`](lean/Crossings/Sharp/PairSparse.lean#L92) · [`Sharp.typical_ae`](lean/Crossings/Sharp/Sampling.lean#L26) · [`Sharp.typical_pass`](lean/Crossings/Sharp/Sampling.lean#L47) · [`Sharp.level_lower_of_passes`](lean/Crossings/Sharp/Count.lean#L67) · [`Sharp.arity_of_inner_eq`](lean/Crossings/Sharp/Count.lean#L142)

**Definitions** [`Sharp.half`](lean/Crossings/Sharp/Word.lean#L10) · [`Sharp.spanN`](lean/Crossings/Sharp/Word.lean#L11) · [`Sharp.start`](lean/Crossings/Sharp/Word.lean#L12) · [`Sharp.lo`](lean/Crossings/Sharp/Word.lean#L13) · [`Sharp.hi`](lean/Crossings/Sharp/Word.lean#L14) · [`Sharp.left`](lean/Crossings/Sharp/Word.lean#L15) · [`Sharp.width`](lean/Crossings/Sharp/Word.lean#L16) · [`Sharp.right`](lean/Crossings/Sharp/Word.lean#L17) · [`Sharp.periodicWindow`](lean/Crossings/Sharp/Limit.lean#L18) · [`Sharp.phaseAbs`](lean/Crossings/Sharp/WordSuffix.lean#L43) · [`Sharp.halfPower`](lean/Crossings/Sharp/Weights.lean#L27) · [`Sharp.mainFactor`](lean/Crossings/Sharp/Weights.lean#L34) · [`Sharp.moving`](lean/Crossings/Sharp/Weights.lean#L36) · [`Sharp.intercept`](lean/Crossings/Sharp/Affine.lean#L18) · [`Sharp.offClass`](lean/Crossings/Sharp/StateProjection.lean#L17) · [`Sharp.Pair.forms`](lean/Crossings/Sharp/PairForms.lean#L15) · [`Sharp.Typical`](lean/Crossings/Sharp/Sampling.lean#L21) · [`Sharp.Passes`](lean/Crossings/Sharp/Count.lean#L18) · [`Sharp.Recovers`](lean/Crossings/Sharp/Limit.lean#L90)

## Checks

[Statements.lean](lean/Statements.lean) pairs each selected proof type with its axiom query and prints the core definitions. [Audit.lean](lean/Audit.lean) covers every public declaration explicitly named in the proof sources under the inventory conventions in [audit.py](checks/audit.py). These include defined predicates and structures. [Closure.lean](lean/Closure.lean) also visits the declarations visible after import, including generated ones. The only permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

The premise check compares the two external input counts and the ordered outer binder shapes for 96 selected declarations. Of these, 34 need neither input, 22 use ST alone and 40 use both. These counts include variants and supplements. The profile check is sensitive to added arguments. It does not check the meaning of an arbitrary predicate or decide whether a cited theorem has been translated correctly. Read the definitions and the source of the cited input alongside the types.

[Interfaces.lean](lean/Interfaces.lean) derives 22 additional statements from the imported library. It includes the two simultaneous finite bounds for parameter vectors, the finite-extension gap, independent states and pairs at all allowed dates for a single full-measure event, obstruction on removed intervals, both orders of recovery over actual vector minima, the prescribed-set construction, the three-term bounds and the sharp four-term threshold. These deductions use the library in one direction only. The library never imports the check file.

[verify.py](checks/verify.py) checks numbering, links, bibliography keys, all nine revisions recorded in the lock file, the input labels in the table and the axiom reports. The lock-file check compares names and commit hashes with the recorded release values. It does not inspect local Git working trees. It also runs five finite calculations. The [finite examples](checks/finite.py) include tied pivots, parity realization, noisy crossings, strip costs, suffix weights and clock tradeoffs. The [support calculation](checks/support.py) exercises cancellation at the boundaries of the support argument. The [construction checks](checks/prescription.py) use actual integer trajectories and rational recurrences and include the fixed-start criterion on finite prefixes. The [word checks](checks/words.py) compare direct forward and inverse rational maps. With `--lean` they compare all the individual answers with `checkWord`. The [three-term checks](checks/sharpness.py) cover the explicit trajectories, the intercept bound, the positive-tolerance criterion and the small sparse monomial families. The computations test examples only. The asymptotic statements use no numerical extrapolation.
