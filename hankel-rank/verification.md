# Verification index

[Article](paper/main.pdf) · [TeX source](paper/main.tex) · [Instructions](README.md#building-and-checking) · [Library](lean/CollatzRank.lean) · [Statement checks](lean/Interfaces.lean) · [Finite tests](checks/README.md)

## Scope

The 25 numbered results of *Finite Hankel Rank, Orbit Peaks, and Explicit Return Bounds for the Collatz Map* are matched below to the Lean declarations. Each heading links to a statement in the TeX source. Each declaration links to its definition in the library. All names below are relative to `CollatzRank`. The index also covers the worked example at $x=3$.

The implication in [Corollary 8.6](#r8-6) takes [`BLS`](lean/CollatzRank/LogInput.lean) as an explicit hypothesis. This is [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://www.mathnet.ru/eng/cheb619). For integers $a,b,c$ with $H=\max(|a|,|b|)$ sufficiently large it states

$$
H^{-4.116201}<|a\log 2+b\log 3+c|.
$$

The proof uses $(a,b,c)=(m,-j,0)$. It does not supply a threshold or a proof of the external theorem. **The other 24 results and the worked example use no external mathematical hypotheses.** The independent Python tests contribute no assumptions.

The [refinement using the least state](README.md#the-least-state) after [Corollary 8.6](#r8-6) has no separate Lean proof. The two finite inequalities follow by starting the sum in [Lemma 8.4](#r8-4) at the first occupied band and repeating the proof of [Theorem 8.5](#r8-5). Only the resulting polynomial bound uses the same external estimate as the corollary.

[Statements.lean](lean/Statements.lean) displays the definitions and the theorem types. [Interfaces.lean](lean/Interfaces.lean) checks the basic conventions and instantiates the main conclusions from their stated hypotheses. [Audit.lean](lean/Audit.lean) prints the axiom dependencies of the indexed declarations. [Closure.lean](lean/Closure.lean) checks all visible declarations from the imported article modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. It also checks which declaration types refer to `BLS`. That separate check matters because an explicit hypothesis does not appear in an axiom report.

## Conventions

| Article | Lean |
| --- | --- |
| Positive integer $x$, shortcut state $n_i$ | `x : ℤ`, `0 < x`, `orbit x i` |
| $E_i$, $C_i=3^{E_i}$ | `evenCount x i`, `scale3 x i`, with rational sequence `powerWord x` |
| $w^{(1)},w^{(0)}$ | `table x true`, `table x false` |
| $\mathcal H_d(v;L)$ | `hankel v (L-d) (d+1)` over `ℚ` |
| $r_L(v)$ | `centralRank v L`, at width $(L-1)/2$ with natural division |
| $h_N,r_N^*,d_N$ | `stateRank x N`, `minTableRank x N`, `bestRank x N` |
| $Q(S)v$, width $d$ | `act Q v`, `Relation v L d Q` |
| Minimal polynomial | `LeastFilter v P`, up to a nonzero scalar unless `P.Monic` is specified |
| $a,p$ | `FirstReturn x a p` includes the period, positivity and minimality on every tail |
| $D(d)$ | `quadLength d` |
| Observation times | `t : ℕ → ℕ`, constrained only through the last observation |
| Logarithms | `Real.log` for natural logs and `Real.logb 2` for base two |

In the recovery interface the flag `weighted` controls **scaling**. Its value is `false` for the states, and `true` for either weighted word. The separate flag `o` in `table x o` selects the **parity**. The natural number $L$ counts entries, while $N$ counts shortcut steps. A finite observation list is represented by any function with that prefix.

## Numbered results

<a id="r1-1"></a>

### [Theorem 1.1](paper/main.tex#L165) · Recovery from a finite word

The two entry points take the finite rank, length and size tests as their only hypotheses besides positivity. The proof works even without an extra $d\ge1$ argument. Unfold `ReturnData` to see the monic kernel formula, the equality of the zero-root multiplicity with $a$, stability at every admissible width, and the divisibility test for every $q>0$. The equation for the kernel includes $Q=0$. For monic $Q$ it gives $Q=P$.

[`state_return_data`](lean/CollatzRank/Article.lean#L69) · [`table_return_data`](lean/CollatzRank/Article.lean#L75) · [`Recovery.readout`](lean/CollatzRank/PeriodTest.lean#L46) · [`Recovery.permanent`](lean/CollatzRank/CycleRank.lean#L17) · [`FirstReturn.unique`](lean/CollatzRank/Article.lean#L19) · [`FirstReturn.before`](lean/CollatzRank/FirstReturn.lean#L57) · [`LeastFilter.permanent`](lean/CollatzRank/Stability.lean#L46) · [`transient_exact`](lean/CollatzRank/Recovery.lean#L66) · [`states_read`](lean/CollatzRank/Recovery.lean#L24) · [`table_reads`](lean/CollatzRank/Recovery.lean#L30)

<a id="r1-2"></a>

### [Theorem 1.2](paper/main.tex#L204) · Bounds for the period

The same witnesses $P,F,a,p$ satisfy the bounds with $m=k-a$. The factor `periodFactor` is $1$ on states and $m$ on weighted words. `Orders` bounds the sum of totients. `Nat.lcmUpto` is $\Lambda$. The integer cutoff is arbitrary, including $0$. The logarithmic estimate has constant $11$. Given any monic solution at the prescribed width, `readReturn` removes the zero root and reduces the known multiple by prime divisions. It tests $Z^q\bmod F$ for being an admissible constant. The theorem verifies the mathematical procedure on rational polynomials. `readReturn` is noncomputable in Lean. The [independent script](checks/examples.py) performs the computation for small examples.

[`Recovery.data`](lean/CollatzRank/Article.lean#L44) · [`period_orders`](lean/CollatzRank/Recovery.lean#L91) · [`Orders.universal`](lean/CollatzRank/PeriodTest.lean#L15) · [`Recovery.bound`](lean/CollatzRank/Recovery.lean#L161) · [`Recovery.log_period`](lean/CollatzRank/CycleRank.lean#L25) · [`Orders.bound`](lean/CollatzRank/OrderBound.lean#L73) · [`log_deadline`](lean/CollatzRank/Deadline.lean#L15) · [`cyclotomic_orders`](lean/CollatzRank/Cyclotomic.lean#L62) · [`scalar_orders`](lean/CollatzRank/Cyclotomic.lean#L86) · [`ReturnData.readReturn_correct`](lean/CollatzRank/PrimeReduction.lean#L88) · [`periodCheck_iff`](lean/CollatzRank/PrimeReduction.lean#L62) · [`stripPrimes_eq`](lean/CollatzRank/PrimeReduction.lean#L36) · [`removable_prime`](lean/CollatzRank/PrimeReduction.lean#L16)

<a id="r1-3"></a>

### [Corollary 1.3](paper/main.tex#L232) · Rank gap

`bestRank` takes the minimum at lengths $N+1,N,N$. The liminf uses `ENNReal.ofReal` of the nonnegative quotient and can be infinite. We also prove convergence to zero in the periodic case and the eventual strict lower bound for a nonperiodic orbit. The explicit sufficient range in `rank_threshold` uses $128\le N$, $2m\le N$ and $x+1<2^m$.

[`rank_dichotomy`](lean/CollatzRank/RankDichotomy.lean#L47) · [`periodic_normRank`](lean/CollatzRank/RankDichotomy.lean#L35) · [`strict_rank`](lean/CollatzRank/RankDichotomy.lean#L17) · [`rank_threshold`](lean/CollatzRank/QuadraticRank.lean#L65)

<a id="r1-4"></a>

### [Theorem 1.4](paper/main.tex#L263) · Sampled states

The number of gaps is called $N$ in the two peak declarations and $M$ in the article. Their conclusions range over all sample indices and all shortcut times, respectively. The exponent constants are $19$ and $20$. `odd_clock` realizes stride $b$ of the accelerated odd map on a positive odd start.

[`sampled_peak`](lean/CollatzRank/SamplePeak.lean#L84) · [`sampled_full_peak`](lean/CollatzRank/SamplePeak.lean#L93) · [`odd_clock`](lean/CollatzRank/OddClock.lean#L78)

<a id="r1-5"></a>

### [Theorem 1.5](paper/main.tex#L279) · Weighted parity words

The list of integer coefficients has length $d+1$ and positive sum of absolute values. Entries at either end can be zero. The two peak estimates are pointwise for every $j\le N$, so taking the finite maximum gives the stated inequalities.

[`shortcut_peak_height`](lean/CollatzRank/PeakHeight.lean#L30) · [`rank_peak_height`](lean/CollatzRank/RankHeight.lean#L86) · [`table_short_relation`](lean/CollatzRank/RankHeight.lean#L52)

<a id="r1-6"></a>

### [Corollary 1.6](paper/main.tex#L292) · Distinct states and total height

The injectivity conditions are on the sampled states and the full prefix separately. The sum in `totalHeight` starts at time $1$. The little-oh statements are limits along sequences. In the sample version the clock, the gap parameter and the number of observations can all vary.

[`sampled_lengths`](lean/CollatzRank/Consequences.lean#L35) · [`sampled_total_height`](lean/CollatzRank/TotalHeight.lean#L52) · [`weighted_total_height`](lean/CollatzRank/TotalHeight.lean#L32) · [`sampled_subquadratic`](lean/CollatzRank/TotalHeight.lean#L64) · [`weighted_subquadratic`](lean/CollatzRank/Consequences.lean#L71)

<a id="r2-1"></a>

### [Lemma 2.1](paper/main.tex#L379) · Rank profile

The profile holds over an arbitrary field. `rank_iff_relation` gives the rational polynomial version at every width $d<L$. The zero word and relations padded with zeros are allowed.

[`wordRank_profile`](lean/CollatzRank/HankelRank.lean#L164) · [`rank_iff_relation`](lean/CollatzRank/Stability.lean#L31)

<a id="r2-2"></a>

### [Lemma 2.2](paper/main.tex#L408) · Finite and infinite relations

In `rank_extension` take $N=L-1$ and $r=d$. Agreement through $N-r+\deg P$ is inclusive. The primitive integral polynomial maps to the rational minimal filter without a degree change. Normalization gives a monic generator. The rank equality and permanence hold for any sequence with that minimal filter.

[`rank_extension`](lean/CollatzRank/SourceFilter.lean#L16) · [`ratPoly_degree`](lean/CollatzRank/IntegerFilter.lean#L23) · [`LeastFilter.rank_eq`](lean/CollatzRank/Stability.lean#L62) · [`LeastFilter.permanent`](lean/CollatzRank/Stability.lean#L46) · [`LeastFilter.normalize`](lean/CollatzRank/PeriodTest.lean#L22)

<a id="r2-3"></a>

### [Lemma 2.3](paper/main.tex#L435) · A small integral relation

The rescaled entries are natural numbers bounded by $V$. Each rational row is a scalar multiple of such a row, which also covers the zero row. The conclusion gives a positive integral one-norm bounded by $(2r+1)^2V$.

[`small_relation`](lean/CollatzRank/Article.lean#L82) · [`matrix_short_relation`](lean/CollatzRank/ShortRelation.lean#L143) · [`double_box`](lean/CollatzRank/ShortRelation.lean#L175)

<a id="r2-4"></a>

### [Lemma 2.4](paper/main.tex#L453) · A common determinant ratio

For two minimal filters with the same polynomial and nonzero constant term, `common_ratio` gives nonvanishing of all four determinants and the cross-multiplied identity, with the determinant size equal to the degree.

[`common_ratio`](lean/CollatzRank/Article.lean#L92) · [`hankel_transport`](lean/CollatzRank/HankelTransport.lean#L49) · [`LeastFilter.det_ne`](lean/CollatzRank/SequenceFilter.lean#L166)

<a id="r3-1"></a>

### [Proposition 3.1](paper/main.tex#L483) · Comparison of the two weighted ranks

For each choice of word the rank of the power sequence of length $N+1$ lies between the word's rank and that rank plus one. Applying the inequalities for both choices gives the comparison.

[`compare_tables`](lean/CollatzRank/TableCompare.lean#L47) · [`mode_word`](lean/CollatzRank/TableCompare.lean#L25)

<a id="r4-1"></a>

### [Lemma 4.1](paper/main.tex#L606) · A bound at the origin

`sample_observations` derives the affine and growth bounds from the actual clock. The source polynomial is primitive, has degree in $[1,r]$, and agrees through $M-r+\deg P$. Every integral factor has one-norm at most $(x+1)2^{6br}$. The factor bound is proved in the library.

[`source_filter`](lean/CollatzRank/SourceFilter.lean#L119) · [`sample_observations`](lean/CollatzRank/SampleData.lean#L88) · [`short_multiple`](lean/CollatzRank/SourceFilter.lean#L55) · [`coeffSize_factor`](lean/CollatzRank/FactorSize.lean#L36)

<a id="r4-2"></a>

### [Lemma 4.2](paper/main.tex#L644) · Duration of a high interval

The high interval has $L+1$ terms. The declarations take $h+L\le M-r$, $2r\le L$ and the strict height threshold at every position. The conclusion is the rational inequality with exponents $b(L+1+r)$ and $15br$.

[`high_window_duration`](lean/CollatzRank/HighWindow.lean#L55) · [`slope_sum_zero`](lean/CollatzRank/SlopeFilter.lean#L107) · [`common_filters`](lean/CollatzRank/IntegerFilter.lean#L76) · [`det_two_readings`](lean/CollatzRank/DeterminantBound.lean#L87) · [`slope_det_bounds`](lean/CollatzRank/SlopeReading.lean#L42) · [`origin_det_bound`](lean/CollatzRank/OriginReading.lean#L34)

<a id="r5-1"></a>

### [Lemma 5.1](paper/main.tex#L779) · Propagation

`propagation` defines $V$ using all forward shifts and states the vanishing test on the span of the two kinds of products. The auxiliary scalar in $Sc-sc\in V$ is arbitrary. The integer threshold is $l(l+3)/2$.

[`propagation`](lean/CollatzRank/Article.lean#L102) · [`shift_span`](lean/CollatzRank/ShiftSpace.lean#L77) · [`quad_initial`](lean/CollatzRank/QuadSpan.lean#L67) · [`quadLength_add`](lean/CollatzRank/QuadSpan.lean#L75)

<a id="r5-2"></a>

### [Proposition 5.2](paper/main.tex#L843) · Recovery of a weighted word

The returned polynomial is minimal for the infinite weighted word. The witnesses give a positive period from time $s$, with $s+q\le 2^d$. Proportional tails recover actual parity. The proof that a first discrepancy is impossible uses the start-size test.

[`table_certificate`](lean/CollatzRank/TablePeriod.lean#L59) · [`table_formal`](lean/CollatzRank/FormalTable.lean#L61) · [`FormalTable.tails`](lean/CollatzRank/TableTails.lean#L79) · [`table_match_all`](lean/CollatzRank/FirstMismatch.lean#L74) · [`parity_unique`](lean/CollatzRank/TablePeriod.lean#L22)

<a id="r6-1"></a>

### [Lemma 6.1](paper/main.tex#L897) · Three starting positions

Use $k=l-1$ in `triple_tails`. The formal recurrence, positivity at time zero, three pairwise distinct values and agreement of the short branch strings suffice for agreement of their entire futures.

[`triple_tails`](lean/CollatzRank/ThreeTails.lean#L19) · [`formal_pair`](lean/CollatzRank/ThreeTails.lean#L58)

<a id="r6-2"></a>

### [Proposition 6.2](paper/main.tex#L919) · Recovery of the states

The proof goes from the quadratic identity to a repeated formal state, rules out the wrong rational branch and supplies an actual period from time $s$ with $s+q\le 2^d$. There is no assumption on the roots of the polynomial.

[`state_certificate`](lean/CollatzRank/StatePeriod.lean#L77) · [`state_formal`](lean/CollatzRank/FormalBranch.lean#L51) · [`formal_repeat`](lean/CollatzRank/StatePeriod.lean#L49) · [`residual_vanish`](lean/CollatzRank/StatePeriod.lean#L12) · [`FormalState.real_of_returns`](lean/CollatzRank/StateDistinct.lean#L77)

<a id="r8-1"></a>

### [Lemma 8.1](paper/main.tex#L1114) · Periods of differences

For each $0<j<p$ the positive periods of the lag-$j$ difference have least element $p$. The mixed difference cannot vanish at every position. Its polynomial formulation is used in the cyclotomic argument.

[`difference_least_period`](lean/CollatzRank/Article.lean#L121) · [`first_difference_period`](lean/CollatzRank/Differences.lean#L32) · [`no_mixed_period`](lean/CollatzRank/Differences.lean#L48)

<a id="r8-2"></a>

### [Theorem 8.2](paper/main.tex#L1141) · State period

The theorem identifies the exact set of cyclotomic indices dividing $p$ whose polynomials divide the tail factor. `PairSupport` includes the case of equal primes. The count uses $c^2-c$ in natural numbers. The cutoff bounds and the fourth-root logarithmic estimate with constant $8$ hold for any least state filter of the positive orbit.

[`state_period_cost`](lean/CollatzRank/StateCost.lean#L94) · [`pair_support`](lean/CollatzRank/PairSupport.lean#L40) · [`cyclotomic_cover`](lean/CollatzRank/Cyclotomic.lean#L29) · [`PairSupport.count`](lean/CollatzRank/PairCount.lean#L70) · [`PairSupport.state_bound`](lean/CollatzRank/PairCount.lean#L88) · [`PairSupport.log_bound`](lean/CollatzRank/StateCost.lean#L34)

<a id="r8-3"></a>

### [Proposition 8.3](paper/main.tex#L1197) · Common weighted polynomial

The common monic polynomial for $C$ and both weighted words has the displayed factorization. `cycleEvens` is $h$. Its relation to $m$ is $p\mid hm$, with $1\le m\le p$. Stabilization for each weighted rank starts at length $2(a+m)$. Coprimality gives $m=p$. The finite test on either word implies equality of both ranks already at the given length.

[`common_table_degree`](lean/CollatzRank/CommonTable.lean#L91) · [`common_table_filter`](lean/CollatzRank/CommonTable.lean#L81) · [`coprime_cycle_rank`](lean/CollatzRank/CycleRank.lean#L82) · [`three_power_degree`](lean/CollatzRank/CycleRank.lean#L39) · [`weighted_cycle_rank`](lean/CollatzRank/CycleRank.lean#L60) · [`table_rank_gap`](lean/CollatzRank/CommonTable.lean#L112)

<a id="r8-4"></a>

### [Lemma 8.4](paper/main.tex#L1237) · Reciprocals on one cycle

Shift to the initial state of the least cycle. Its positions before the return are distinct. The sum over this cycle is at most $120$. The proof includes the binary moment calculation and does not assume a computed bound on odd reciprocals.

[`reciprocal_sum_bound`](lean/CollatzRank/CycleBands.lean#L170) · [`FirstReturn.distinct_path`](lean/CollatzRank/CycleBands.lean#L176) · [`FirstReturn.on_cycle`](lean/CollatzRank/CycleBands.lean#L188) · [`cycle_band`](lean/CollatzRank/CycleBands.lean#L89) · [`odd_count_moment`](lean/CollatzRank/BinaryMoment.lean#L76)

<a id="r8-5"></a>

### [Theorem 8.5](paper/main.tex#L1278) · A bound at the weighted degree

For every positive $m$ with $p\mid hm$ the integer $j$ is specified by $pj=(p-h)m$. The upper bound is multiplied by $p>0$. Both strict positivity of the linear form and the constant $40$ are part of the proof. The last declaration starts with one finite weighted word, derives the divisibility and takes $m$ equal to its rank minus the least preperiod.

[`weighted_log_gap`](lean/CollatzRank/CycleLog.lean#L88) · [`FirstReturn.log_defect`](lean/CollatzRank/CycleLog.lean#L67) · [`cycle_count`](lean/CollatzRank/CycleLog.lean#L20) · [`table_rank_gap`](lean/CollatzRank/CommonTable.lean#L112)

<a id="r8-6"></a>

### [Corollary 8.6](paper/main.tex#L1311) · Polynomial bound for weighted words

This is the sole conditional declaration in the index. `BLS` is the external hypothesis described above. The existential threshold for $m$ is uniform in the cycle, and there is no stated numerical value for it.

[`weighted_polynomial`](lean/CollatzRank/LogInput.lean#L22)

<a id="r9-1"></a>

### [Proposition 9.1](paper/main.tex#L1362) · Small ranks from a single branch

For $N\ge2$ the criterion for state rank one is divisibility of $x$ by $2^N$. The least pair at $x=2^N$ is $(N-1,2)$. These examples have arbitrarily late first returns at fixed rank. For $x=2^N-1$, $N\ge1$, the states increase strictly, their rank is $\min(N,2)$ and the even word vanishes.

[`rank_one_iff`](lean/CollatzRank/RankOne.lean#L84) · [`division_prefix`](lean/CollatzRank/RankOne.lean#L77) · [`dyadic_first_return`](lean/CollatzRank/RankOne.lean#L115) · [`arbitrarily_late_at_rank_one`](lean/CollatzRank/RankOne.lean#L142) · [`all_odd_exact`](lean/CollatzRank/RankOne.lean#L160) · [`all_odd_example`](lean/CollatzRank/AllOdd.lean#L30) · [`all_odd_formula`](lean/CollatzRank/AllOdd.lean#L12) · [`all_odd_step`](lean/CollatzRank/AllOdd.lean#L23)

<a id="r9-2"></a>

### [Theorem 9.2](paper/main.tex#L1390) · A delayed increase in rank

The block parameter is called $p$ in the formal construction and $s$ in the article. The identity $8L+16=d(d+4)$ avoids truncated division. The construction supplies a positive start, the monic relation and its uniqueness, the entire rank plateau and the rank at $L+1$. The last declaration gives examples at arbitrarily large ranks for each threshold $f(d)=o(d^2)$, with no simultaneous bound on the start.

[`Blocks.quadratic_barrier`](lean/CollatzRank/Barrier.lean#L91) · [`Blocks.model_least`](lean/CollatzRank/ModelRank.lean#L121) · [`matched_kernel`](lean/CollatzRank/Barrier.lean#L75) · [`rank_jump`](lean/CollatzRank/Barrier.lean#L43) · [`realize_parities`](lean/CollatzRank/ParityLift.lean#L28) · [`Blocks.no_short_threshold`](lean/CollatzRank/Barrier.lean#L127)

## Worked example

The first five odd observations give determinant $-16$ and miss the peak $8$. The three leading determinants at size six are $3^5,-3^{18},3^{19}$. The monic filters have degree six and the least return pair is $(4,2)$. The last three declarations below explain the row reduction and the minimality test.

[`three_samples`](lean/CollatzRank/WorkedExample.lean#L139) · [`three_return`](lean/CollatzRank/WorkedExample.lean#L92) · [`three_states`](lean/CollatzRank/WorkedExample.lean#L108) · [`three_tables`](lean/CollatzRank/WorkedExample.lean#L120) · [`three_tests`](lean/CollatzRank/WorkedExample.lean#L133) · [`transient_det`](lean/CollatzRank/WorkedExample.lean#L18) · [`six_det`](lean/CollatzRank/WorkedExample.lean#L51) · [`six_rank`](lean/CollatzRank/WorkedExample.lean#L66)
