# Verification index

[Article](paper/main.pdf) · [TeX](paper/main.tex) · [Build and checks](README.md#building-and-checking) · [Result audit](lean/Audit/Main.lean) · [Definitions](lean/Audit/Definitions.lean) · [Premises](lean/Audit/Contracts.lean) · [Axiom closure](lean/Audit/Closure.lean)

## Scope

All **29 numbered mathematical results** have proofs in Lean, sometimes assembled from several declarations or specialized from a more general theorem. The costed implementation in [8.1](#r8-1) computes the same prices and tracks the operation count and largest primitive result. Neither compiler performance nor the accompanying Python checks are formalized. No external number-theoretic hypothesis is used. This article proves equivalences with the Collatz conjecture and leaves the conjecture open.

| Question | Starting points |
| --- | --- |
| How do two tables determine a finite array? | [Grouping and products](#r5-4), [individual rows](#r8-1) |
| What is recovered in the limit? | [Component recovery](#r1-1), [summing the phases](#r5-2), [separation](#r6-1) |
| How many winners persist? | [Escaping components](#r5-3), [rotation on a given cycle](#r6-2) |
| Can an atom win forever and have zero mass? | [Phase minima](#r1-2), [exact stabilization](#r5-1) |
| What does the correction bound? | [Births](#r3-2), [moments](#r3-3), [variation and error](#r3-4) |
| How do the equivalents differ? | [Two extrema](#r1-3), [scalar tests](#r6-3), [one endpoint](#r7-3), [integer test](#r8-2) |

## Reading the statements

Unqualified declarations below are in `Collatz.Histories`. `B2.` denotes `Collatz.B2.` in the earlier project. The ordinary and shortcut maps act on natural numbers. The odd map is totalized in Lean, and statements about its positive odd orbits use `x%2=1`. The arrays extend by zero off their support. `∀ᶠ n in atTop` means “for all sufficiently large $n$”. The index of an array is a pair of natural numbers.

| Article | Lean | Convention |
| --- | --- | --- |
| $S_n,G_n,h_n,E_n$ | `dur`, `gain`, `bias`, `cost` | Length first, start second |
| $H_n,V_n,b_n,R_n$ | `B2.table`, `value`, `jump`, `factor` | Length first, endpoint second. `inc` is the log factor |
| $Y_n,\mathcal X_n,\mu_n$ | `rows`, `labels`, `mass` | `score` is the unrestricted $f_n$, `atom` its limit |
| $A_n,B_{n+1},\mathcal L_n$ | `board n`, `births n`, `loss n` | `mass 0` is zero. Births enter at the next layer |
| $J_n,D_n,\mathcal U_n(K)$ | `meanJump n`, `size n`, `corrected K n` | `upper` is the auxiliary specialization $K=28$ |
| $c_i,q_i,w_i$ | `exactMin x i`, `floorAt x i`, `share x i` | Logarithmic coordinates. `points` and `future` precede closure |
| $\nu_n,\nu$ | `observed`, `limitArray` | `seen` and `tag` use the observed and true pairs |
| $\varepsilon_n$ | `misplaced n` | The sum of $f$ over visible labels sent to an incorrect pair |
| $C$, cycle test | `turn`, `Ready`, `checkTurn`, `turnStarts` | Fixed cycle supplied, including inactive rows. For depth $n=k+1$, use `turnStarts C k` |
| $m_n,\log M_n,M_n$ | `least`, `peak`, `largest` | Positive levels. The fixed label or row is removed |
| $p_n(y)$ | `row n y` | At layer $n=k+1$ the two columns are `row k` and `row (k+1)` |

The [premise checks](lean/Audit/Contracts.lean) restate the principal targets independently, including the ordinary positive-integer conjecture, both optimizations, the supremum over orbit sums, the finite and omega derivatives, thresholds and executable comparisons. These checks guard against extra arguments. The [closure scan](lean/Audit/Closure.lean) checks all visible project declarations, including generated ones, against the three permitted Lean axioms. Neither a successful build nor the links themselves establish that an informal statement has been interpreted correctly.

## Numbered results

<a id="r1-1"></a>

### Theorem 1.1 · Component recovery

[`thm:recovery`](paper/main.tex#L222) · [Audit](lean/Audit/Main.lean#L8)

A name is the least permanent winner in a component. A nonzero second coordinate gives the least period under $U$. The least upper bound for escape is over **one sum per actual start**. The executable limit uses the logarithm of the ratio of two integer products. The two input vectors each span just one period. The array error is at most the label error plus twice the misassigned limiting mass.

[`component_recovery`](lean/Histories/Results.lean#L74) · [`summable_variation`](lean/Histories/Variation.lean#L83) · [`mass_l1`](lean/Histories/Limits.lean#L75) · [`atom_summable`](lean/Histories/Limits.lean#L52) · [`stable_mass`](lean/Histories/Stability.lean#L111) · [`atom_positive`](lean/Histories/Stability.lean#L96) · [`component_pos`](lean/Histories/Names.lean#L18) · [`cycle_recovery`](lean/Histories/Cycle.lean#L95) · [`series_lub`](lean/Histories/EndpointLimits.lean#L48) · [`name_eq`](lean/Histories/Names.lean#L43) · [`array_at`](lean/Histories/Groups.lean#L61) · [`array_other`](lean/Histories/Groups.lean#L68) · [`array_sum`](lean/Histories/Groups.lean#L77) · [`recovery_l1`](lean/Histories/Groups.lean#L80) · [`misplaced_finite`](lean/Histories/Misplaced.lean#L36) · [`misplaced_zero`](lean/Histories/Misplaced.lean#L42) · [`matched_lower`](lean/Histories/Misplaced.lean#L73) · [`array_error`](lean/Histories/Misplaced.lean#L98) · [`array_recovery_bound`](lean/Histories/Misplaced.lean#L115) · [`scalar_identity`](lean/Histories/Groups.lean#L113) · [`scalar_recovery`](lean/Histories/Groups.lean#L119) · [`executable_recovery`](lean/Histories/ExactBlocks.lean#L44) · [`two_columns`](lean/Histories/Columns.lean#L82) · [`finite_column_recovery`](lean/Histories/Columns.lean#L95) · [`support_stable`](lean/Histories/Support.lean#L62)

<a id="r1-2"></a>

### Theorem 1.2 · Phase minima

[`thm:phase`](paper/main.tex#L292) · [Audit](lean/Audit/Main.lean#L60)

The phase is the base time minus the competing length. Shares are differences of logarithmic minima. The sum over integer phases uses `HasSum`, with no prescription for ordering positive and negative phases.

[`phase_minima`](lean/Histories/Results.lean#L90) · [`minima`](lean/Histories/Order.lean#L104) · [`omega_derivatives`](lean/Histories/Derivatives.lean#L136) · [`read_phase`](lean/Histories/Significand.lean#L45) · [`phase_mass`](lean/Histories/Stability.lean#L114) · [`cycle_series`](lean/Histories/PhaseSum.lean#L57) · [`escape_series`](lean/Histories/PhaseSum.lean#L35)

<a id="r1-3"></a>

### Theorem 1.3 · Two extrema

[`thm:extrema`](paper/main.tex#L335) · [Audit](lean/Audit/Main.lean#L76)

Each Boolean test compares layers $k+1$ and $k+2$. The two equivalences are separate. Failure implies eventual constancy of both extrema. The paper does not prove that either Boolean sequence has arbitrarily late true values.

[`least_mono`](lean/Histories/Extrema.lean#L123) · [`largest_anti`](lean/Histories/Extrema.lean#L131) · [`largest_bounds`](lean/Histories/Extrema.lean#L117) · [`excess_iff`](lean/Histories/Conjecture.lean#L123) · [`rises_iff`](lean/Histories/Criteria.lean#L98) · [`drops_iff`](lean/Histories/Criteria.lean#L105) · [`freeze`](lean/Histories/Criteria.lean#L51) · [`least_iff_escape`](lean/Histories/Results.lean#L26) · [`maximum_iff`](lean/Histories/Results.lean#L34) · [`integer_rises`](lean/Histories/Tests.lean#L76) · [`rational_drops`](lean/Histories/Tests.lean#L79)

<a id="r2-1"></a>

### Lemma 2.1 · The two periods

[`lem:code`](paper/main.tex#L410) · [Audit](lean/Audit/Main.lean#L100)

`offset` has both the deletion recursion and the explicit prefix sum. The congruence, realization and simultaneous translations include the empty word. The two representatives have the same nonnegative lift index.

[`rows_card`](lean/Histories/WordValues.lean#L19) · [`offset_odd`](lean/Histories/Code.lean#L36) · [`offset_sum`](lean/Histories/WordValues.lean#L36) · [`bias_word`](lean/Histories/WordValues.lean#L50) · [`word_record`](lean/Histories/WordValues.lean#L65) · [`coded`](lean/Histories/Code.lean#L42) · [`read_code`](lean/Histories/Code.lean#L55) · [`code_iff`](lean/Histories/Code.lean#L85) · [`least_start`](lean/Histories/Periods.lean#L36) · [`word_mod`](lean/Histories/Periods.lean#L42) · [`translate_word`](lean/Histories/Periods.lean#L49) · [`periods`](lean/Histories/Periods.lean#L60) · [`least_iff`](lean/Histories/Representative.lean#L18) · [`energy_clock`](lean/Histories/Core.lean#L139) · [`energy_gain`](lean/Histories/Core.lean#L148)

<a id="r2-2"></a>

### Lemma 2.2 · The table and its labels

[`lem:table`](paper/main.tex#L442) · [Audit](lean/Audit/Main.lean#L132)

The imported table at depth $k+1$ tests exponents 0 through $k+3$. The zero exponent and illegal entries give zero. The bound on arbitrary histories is independent of the truncation. `maxima` checks both optimizations on actual starts.

[`B2.table`](../critical-records/lean/Records/Bellman.lean#L27) · [`B2.legal_step`](../critical-records/lean/Records/Bellman.lean#L34) · [`B2.table_nn`](../critical-records/lean/Records/Bellman.lean#L63) · [`B2.table_floor`](../critical-records/lean/Records/Bellman.lean#L69) · [`B2.big_gap`](../critical-records/lean/Records/Bellman.lean#L93) · [`B2.Path.le_table`](../critical-records/lean/Records/Bellman.lean#L105) · [`B2.table_attains`](../critical-records/lean/Records/Bellman.lean#L78) · [`B2.table_period`](../critical-records/lean/Records/Period.lean#L28) · [`actual`](lean/Histories/Core.lean#L78) · [`identify`](lean/Histories/Core.lean#L86) · [`maxima`](lean/Histories/FullRows.lean#L19) · [`table_lt`](lean/Histories/Rows.lean#L41) · [`row_exists`](lean/Histories/Rows.lean#L130) · [`row_unique`](lean/Histories/Rows.lean#L141)

<a id="r2-3"></a>

### Proposition 2.3 · Prefix and mass identities

[`prop:prefix`](paper/main.tex#L494) · [Audit](lean/Audit/Main.lean#L162)

The unrestricted score is set to zero on a loss. Membership also tests the representative cutoff. A fixed start need not be displayed at its first win.

[`win_prefix_le`](lean/Histories/Labels.lean#L140) · [`margin_bounds`](lean/Histories/Representative.lean#L52) · [`margin_anti`](lean/Histories/Representative.lean#L69) · [`record_score`](lean/Histories/Representative.lean#L59) · [`score_le`](lean/Histories/Rows.lean#L168) · [`displayed_iff`](lean/Histories/FullRows.lean#L28) · [`label_interval`](lean/Histories/FullRows.lean#L32) · [`eventually_mass`](lean/Histories/Labels.lean#L113) · [`reindex`](lean/Histories/Labels.lean#L50) · [`board_tsum`](lean/Histories/Variation.lean#L26) · [`mass_one`](lean/Histories/Fixed.lean#L50) · [`only_one`](lean/Histories/Fixed.lean#L53) · [`dyadic_mean`](lean/Histories/Representative.lean#L83)

<a id="r2-4"></a>

### Lemma 2.4 · Division counts and candidates

[`lem:clocks`](paper/main.tex#L545) · [Audit](lean/Audit/Main.lean#L190)

The bounds concern a path with a strict improvement. They impose no artificial cutoff on the set of histories used to define the optimum.

[`numerator_step`](lean/Histories/ClockBound.lean#L19) · [`numerator_bound`](lean/Histories/ClockBound.lean#L35) · [`duration_bound`](lean/Histories/ClockBound.lean#L43) · [`record_strip`](lean/Histories/ClockBound.lean#L61) · [`guess_winner`](lean/Histories/Solver.lean#L55)

<a id="r2-5"></a>

### Lemma 2.5 · Paired increments

[`lem:pairs`](paper/main.tex#L615) · [Audit](lean/Audit/Main.lean#L202)

Children are indexed by starting labels. The empty sum at a missing exponent is zero. The extra comparison at an even exponent gives equality in each odd-even pair.

[`parent_eq`](lean/Histories/Parent.lean#L21) · [`child_unique`](lean/Histories/Parent.lean#L63) · [`lift_unique`](lean/Histories/Parent.lean#L76) · [`jump_child`](lean/Histories/Parent.lean#L98) · [`scaled_compare`](lean/Histories/Transfer.lean#L64) · [`earlier_child`](lean/Histories/Siblings.lean#L81) · [`paired_child`](lean/Histories/Siblings.lean#L107) · [`weightAt_child`](lean/Histories/Weights.lean#L20) · [`weightAt_nn`](lean/Histories/Weights.lean#L28) · [`weightAt_compare`](lean/Histories/Weights.lean#L41) · [`weightAt_pairs`](lean/Histories/Weights.lean#L50) · [`weightAt_bound`](lean/Histories/Weights.lean#L55)

<a id="r3-1"></a>

### Lemma 3.1 · Reciprocal sum

[`lem:sparse`](paper/main.tex#L675) · [Audit](lean/Audit/Main.lean#L228)

At most $k+1$ distinct positive lift indices lie below or at $2^k$ for one parent. This is the order-statistic inequality with the index shifted by two. The reciprocal bound holds for every subset, including the empty set.

[`lift_pos`](lean/Histories/Parent.lean#L82) · [`lift_mod`](lean/Histories/Parent.lean#L85) · [`sparse_card`](lean/Histories/Sparse.lean#L20) · [`sparse_harmonic`](lean/Histories/Sparse.lean#L77) · [`harmonic_sharp`](lean/Histories/Sparse.lean#L65) · [`sparse_sharp`](lean/Histories/Layers.lean#L64)

<a id="r3-2"></a>

### Proposition 3.2 · Birth mass

[`prop:births`](paper/main.tex#L705) · [Audit](lean/Audit/Main.lean#L242)

Both comparisons use the moment at the **new** level. In Lean `births n` is $B_{n+1}$. The separate estimate `births_bound` uses the old level and is not needed for the coefficient 27.

[`fresh_iff`](lean/Histories/Labels.lean#L134) · [`sum_layers`](lean/Histories/Layers.lean#L17) · [`weighted_bound`](lean/Histories/Weighted.lean#L70) · [`fresh_third`](lean/Histories/FreshMass.lean#L65) · [`arrival_lower`](lean/Histories/Sandwich.lean#L18) · [`arrival_upper`](lean/Histories/Sandwich.lean#L31) · [`births_lower`](lean/Histories/Sandwich.lean#L63) · [`births_upper`](lean/Histories/Sandwich.lean#L70)

<a id="r3-3"></a>

### Lemma 3.3 · Moment bounds

[`lem:moment`](paper/main.tex#L753) · [Audit](lean/Audit/Main.lean#L260)

The active-row expressions equal the full-period moments. Lean uses $b\sqrt b$ and the cubic inequality in `young`. The rational majorants are $874/1000$ and $96455/100000$. The strict budget uses the same-depth birth bound.

[`jump_inactive`](lean/Histories/FullRows.lean#L39) · [`mean_full`](lean/Histories/FullRows.lean#L44) · [`moment_full`](lean/Histories/FullRows.lean#L47) · [`size_full`](lean/Histories/FullRows.lean#L58) · [`size_pos`](lean/Histories/Budget.lean#L50) · [`card_active`](lean/Histories/Budget.lean#L24) · [`mean_ineq`](lean/Histories/Budget.lean#L67) · [`mean_bound`](lean/Histories/Budget.lean#L79) · [`scale_sum`](lean/Histories/Power.lean#L48) · [`moment_step`](lean/Histories/Power.lean#L95) · [`size_step`](lean/Histories/Power.lean#L104) · [`sharp_budget`](lean/Histories/Sandwich.lean#L91)

<a id="r3-4"></a>

### Theorem 3.4 · Variation and upper bounds

[`thm:variation`](paper/main.tex#L792) · [Audit](lean/Audit/Main.lean#L286)

The sum of variations starts at zero. `total` includes the fixed row. The strict bound on missing mass controls eventual atoms currently absent, with no bound on the time of the last loss. The infimum is over positive depths only.

[`balance`](lean/Histories/Accounting.lean#L50) · [`variation_split`](lean/Histories/Accounting.lean#L36) · [`variation_total`](lean/Histories/Accounting.lean#L73) · [`summable_births`](lean/Histories/Accounting.lean#L53) · [`summable_loss`](lean/Histories/Accounting.lean#L58) · [`summable_variation`](lean/Histories/Variation.lean#L83) · [`mass_l1`](lean/Histories/Limits.lean#L75) · [`board_limit`](lean/Histories/Limits.lean#L69) · [`error_identity`](lean/Histories/Missing.lean#L79) · [`missing_le`](lean/Histories/Missing.lean#L61) · [`tail_bound`](lean/Histories/Accounting.lean#L87) · [`decrease_gap`](lean/Histories/Totals.lean#L20) · [`corrected_decreases`](lean/Histories/Sandwich.lean#L98) · [`corrected_limit`](lean/Histories/Sandwich.lean#L108) · [`excess_lt_corrected`](lean/Histories/Sandwich.lean#L113) · [`corrected_inf`](lean/Histories/Totals.lean#L29)

<a id="r4-1"></a>

### Lemma 4.1 · Uniform energy tail

[`lem:tail`](paper/main.tex#L861) · [Audit](lean/Audit/Main.lean#L320)

`Simple n x` concerns the first $n$ inputs and excludes the terminal vertex. An infinite such sequence is an injective forward orbit. The power estimate uses the integer exponent 25 and entails the stated decay.

[`parity_sum`](lean/Histories/BitCount.lean#L52) · [`high_card`](lean/Histories/BitCount.lean#L61) · [`low_image`](lean/Histories/BitCount.lean#L79) · [`count_raw`](lean/Histories/Visit.lean#L22) · [`count_step`](lean/Histories/Visit.lean#L28) · [`visit_bound`](lean/Histories/Visit.lean#L95) · [`uniform_tail`](lean/Histories/PathTail.lean#L67) · [`high_bound`](lean/Histories/HeightTail.lean#L23) · [`high_sum`](lean/Histories/HeightTail.lean#L49) · [`infinite_bound`](lean/Histories/HeightTail.lean#L59)

<a id="r4-2"></a>

### Lemma 4.2 · Common endpoint

[`lem:common`](paper/main.tex#L944) · [Audit](lean/Audit/Main.lean#L342)

`Below x c` means $c<E_n(x)$ at some finite $n$. The uniform meeting time is chosen before the phase, source and coordinate. The infinite case is expressed by convergence to the order filter `atTop`.

[`first_reduce`](lean/Histories/First.lean#L72) · [`First.simple`](lean/Histories/First.lean#L85) · [`Escapes.avoid`](lean/Histories/First.lean#L109) · [`late_first`](lean/Histories/First.lean#L126) · [`common_time`](lean/Histories/Phase.lean#L126) · [`above_phase`](lean/Histories/Order.lean#L25) · [`phase_limit_finite`](lean/Histories/EndpointLimits.lean#L27) · [`phase_limit_infinite`](lean/Histories/EndpointLimits.lean#L38)

<a id="r4-3"></a>

### Lemma 4.3 · Deleting initial steps

[`lem:local`](paper/main.tex#L993) · [Audit](lean/Audit/Main.lean#L360)

Local statements use neighborhoods of the proposed real limit. A shorter path has a source prime to three. The sign reverses on passing to the energy difference.

[`significant_last`](lean/Histories/Local.lean#L48) · [`cost_local`](lean/Histories/Local.lean#L64) · [`future_local`](lean/Histories/Local.lean#L101)

<a id="r4-4"></a>

### Proposition 4.4 · Order and accumulation

[`prop:derived`](paper/main.tex#L1031) · [Audit](lean/Audit/Main.lean#L368)

The derivative is the topological derived set, with the point itself deleted in the accumulation condition. Order zero is included in the intersection at omega. `finite_initial` includes the boundary of the interval.

[`unit_points`](lean/Histories/Phase.lean#L38) · [`future_wf`](lean/Histories/Order.lean#L46) · [`well_order`](lean/Histories/Order.lean#L76) · [`exact_least`](lean/Histories/Order.lean#L96) · [`floor_least`](lean/Histories/Order.lean#L93) · [`minima`](lean/Histories/Order.lean#L104) · [`derived_sandwich`](lean/Histories/Derivatives.lean#L69) · [`closure_units`](lean/Histories/Derivatives.lean#L77) · [`derivatives`](lean/Histories/Derivatives.lean#L104) · [`omega_derivatives`](lean/Histories/Derivatives.lean#L136) · [`finite_initial`](lean/Histories/Initial.lean#L28)

<a id="r5-1"></a>

### Proposition 5.1 · Exact stabilization

[`prop:stable`](paper/main.tex#L1096) · [Audit](lean/Audit/Main.lean#L392)

The integer equation $n-k=i$ keeps negative phases in scope. Equality holds at every sufficiently late aligned endpoint. `HasOddPart` allows negative as well as positive powers of two by clearing denominators.

[`floor_eventual`](lean/Histories/Stability.lean#L37) · [`inc_eventual`](lean/Histories/Stability.lean#L50) · [`floor_rec`](lean/Histories/Order.lean#L115) · [`share_pos`](lean/Histories/Order.lean#L125) · [`from_minimum`](lean/Histories/Stability.lean#L66) · [`permanent_point`](lean/Histories/Stability.lean#L58) · [`winner_unique`](lean/Histories/Stability.lean#L82) · [`phase_rule`](lean/Histories/Stability.lean#L122) · [`normalized_source`](lean/Histories/Significand.lean#L30) · [`read_phase`](lean/Histories/Significand.lean#L45) · [`stable_score`](lean/Histories/Stability.lean#L103) · [`stable_mass`](lean/Histories/Stability.lean#L111) · [`atom_positive`](lean/Histories/Stability.lean#L96)

<a id="r5-2"></a>

### Proposition 5.2 · One component

[`prop:sum`](paper/main.tex#L1144) · [Audit](lean/Audit/Main.lean#L420)

Lean compares sums on finite phase intervals with finite sums of atoms first. In the escaping case a forward series is identified by its partial sums. The proof does not require a maximizing source. At any fixed phase a share greater than $\log(10/9)$ characterizes the component of one.

[`finite_coverage`](lean/Histories/Component.lean#L58) · [`interval_lower`](lean/Histories/Component.lean#L84) · [`Returns.floor_shift`](lean/Histories/Cycle.lean#L25) · [`cycle_shares`](lean/Histories/EndpointLimits.lean#L59) · [`cycle_recovery`](lean/Histories/Cycle.lean#L95) · [`cycle_series`](lean/Histories/PhaseSum.lean#L57) · [`fixed_share`](lean/Histories/FixedPhase.lean#L18) · [`small_share`](lean/Histories/FixedPhase.lean#L27) · [`phase_threshold`](lean/Histories/FixedPhase.lean#L41) · [`all_phases_iff`](lean/Histories/FixedPhase.lean#L49) · [`forward_sum`](lean/Histories/EndpointLimits.lean#L20) · [`series_lub`](lean/Histories/EndpointLimits.lean#L48) · [`escape_series`](lean/Histories/PhaseSum.lean#L35) · [`component_pos`](lean/Histories/Names.lean#L18) · [`has_permanent`](lean/Histories/Names.lean#L23)

<a id="r5-3"></a>

### Proposition 5.3 · Maxima on phase tails

[`prop:tails`](paper/main.tex#L1206) · [Audit](lean/Audit/Main.lean#L452)

The bound on the phase is inclusive. The first positive share in this tail identifies a maximizer of forward energy. The supremum over the whole component is attained exactly when the phases of positive share have a least element. A winner's orbit sum need not be its share.

[`tail_shares`](lean/Histories/TailShares.lean#L25) · [`next_share`](lean/Histories/TailShares.lean#L37) · [`energy_floor`](lean/Histories/TailShares.lean#L59) · [`tail_max`](lean/Histories/TailShares.lean#L68) · [`winner_dominates`](lean/Histories/TailShares.lean#L83) · [`winner_lub`](lean/Histories/TailShares.lean#L89) · [`strict_energy`](lean/Histories/TailShares.lean#L100) · [`attained_iff_first`](lean/Histories/TailShares.lean#L108) · [`escape_infinite`](lean/Histories/TailShares.lean#L131)

<a id="r5-4"></a>

### Proposition 5.4 · Finite grouping

[`prop:groups`](paper/main.tex#L1273) · [Audit](lean/Audit/Main.lean#L472)

Meetings can use unequal times. Return lengths are differences of times on a single path. Finite reachability uses at most one round per visible label. The name and period stabilize separately for each permanent winner. At each fixed pair the presence of mass eventually agrees with the limit.

[`group_safe`](lean/Histories/Observed.lean#L42) · [`observed_length`](lean/Histories/Observed.lean#L78) · [`seen_eventual`](lean/Histories/Observed.lean#L103) · [`singleton_one`](lean/Histories/FixedBlock.lean#L33) · [`seen_one`](lean/Histories/FixedBlock.lean#L38) · [`unresolved`](lean/Histories/FixedBlock.lean#L54) · [`observed_one`](lean/Histories/FixedBlock.lean#L61) · [`explore_eq`](lean/Histories/Flood.lean#L38) · [`wave_eq`](lean/Histories/Flood.lean#L49) · [`reachable_eq`](lean/Histories/Flood.lean#L101) · [`assign_eq`](lean/Histories/ObservedCode.lean#L54) · [`readBlock_pos`](lean/Histories/ObservedCode.lean#L62) · [`readBlock_exact`](lean/Histories/ExactBlocks.lean#L24) · [`readBlock_log`](lean/Histories/ExactBlocks.lean#L36) · [`grouped_l1`](lean/Histories/Push.lean#L84) · [`seen_leader`](lean/Histories/Support.lean#L20) · [`observed_pos_iff`](lean/Histories/Support.lean#L32) · [`array_pos_iff`](lean/Histories/Support.lean#L49) · [`support_stable`](lean/Histories/Support.lean#L62) · [`absent_stable`](lean/Histories/Support.lean#L71)

<a id="r6-1"></a>

### Theorem 6.1 · Two contributions

[`thm:separate`](paper/main.tex#L1377) · [Audit](lean/Audit/Main.lean#L514)

Soundness holds on any odd row. The existence test also requires an active row different from one. Success is a finite cycle certificate. A failed test gives no escape certificate.

[`simple_cutoff`](lean/Histories/Detector.lean#L70) · [`detected_iff`](lean/Histories/Detector.lean#L27) · [`detected_sound`](lean/Histories/Detector.lean#L89) · [`test_correct`](lean/Histories/Detector.lean#L132) · [`certificate_iff`](lean/Histories/CutoffCode.lean#L34) · [`certificate_complete`](lean/Histories/CutoffCode.lean#L49) · [`fixed_detection`](lean/Histories/Edges.lean#L21) · [`periodic_separation`](lean/Histories/Separation.lean#L118) · [`escape_separation`](lean/Histories/Separation.lean#L134) · [`finite_cycle_detection`](lean/Histories/Types.lean#L53) · [`fires_eventually`](lean/Histories/Types.lean#L44)

<a id="r6-2"></a>

### Theorem 6.2 · Rotation of the cycle rows

[`thm:rotation`](paper/main.tex#L1422) · [Audit](lean/Audit/Main.lean#L538)

The product is bounded below at every positive depth. The stopping test on a supplied cycle checks **all** its rows. Once it succeeds, its active rows give the permanent winners and their exact masses. It is sufficient for equality, not necessary. The comparison in 6.1 for the existence of an extra cycle is a different test.

[`turn_total`](lean/Histories/Rotation.lean#L146) · [`turn_excess`](lean/Histories/Rotation.lean#L155) · [`turn_lower`](lean/Histories/Rotation.lean#L162) · [`turn_factor_lower`](lean/Histories/Rotation.lean#L174) · [`eventually_ready`](lean/Histories/Rotation.lean#L58) · [`Ready.next`](lean/Histories/Rotation.lean#L77) · [`Ready.later`](lean/Histories/Rotation.lean#L91) · [`last_on_turn`](lean/Histories/Rotation.lean#L98) · [`value_rotation`](lean/Histories/Rotation.lean#L109) · [`inc_rotation`](lean/Histories/Rotation.lean#L125) · [`factor_rotation`](lean/Histories/Rotation.lean#L131) · [`turn_equal`](lean/Histories/Rotation.lean#L168) · [`turn_product`](lean/Histories/Rotation.lean#L180) · [`turn_continue`](lean/Histories/Rotation.lean#L191) · [`turn_permanent`](lean/Histories/Rotation.lean#L202) · [`turn_entered`](lean/Histories/Rotation.lean#L217) · [`turn_labels`](lean/Histories/Rotation.lean#L239) · [`turn_card`](lean/Histories/Rotation.lean#L251) · [`turn_bound`](lean/Histories/Rotation.lean#L256) · [`checkTurn_iff`](lean/Histories/TurnCode.lean#L31) · [`checkTurn_stops`](lean/Histories/TurnCode.lean#L37) · [`turnStarts_exact`](lean/Histories/TurnCode.lean#L41) · [`fixed_turn_example`](lean/Histories/TurnCode.lean#L71) · [`finite_iff_cyclic`](lean/Histories/TurnCode.lean#L57)

<a id="r6-3"></a>

### Corollary 6.3 · Criteria from the sums

[`cor:sums`](paper/main.tex#L1502) · [Audit](lean/Audit/Main.lean#L588)

The ordinary map is unaccelerated at an odd input. Only positive integers occur in the conjecture. A cycle outside the fixed component and the existence of an escaping orbit are tested separately.

[`conventional_iff`](lean/Histories/Conjecture.lean#L81) · [`shortcut_iff`](lean/Histories/Conjecture.lean#L88) · [`conjecture_iff_permanent`](lean/Histories/Conjecture.lean#L100) · [`excess_iff`](lean/Histories/Conjecture.lean#L123) · [`board_iff`](lean/Histories/Criteria.lean#L116) · [`product_iff`](lean/Histories/Totals.lean#L49) · [`infimum_iff`](lean/Histories/Totals.lean#L36) · [`arbitrarily_small`](lean/Histories/Results.lean#L47) · [`cycleTotal_pos`](lean/Histories/Types.lean#L73) · [`escapeTotal_pos`](lean/Histories/Types.lean#L99) · [`two_obstructions`](lean/Histories/Types.lean#L117) · [`split_criterion`](lean/Histories/Results.lean#L60)

<a id="r7-1"></a>

### Lemma 7.1 · All odd starts

[`lem:all`](paper/main.tex#L1535) · [Audit](lean/Audit/Main.lean#L614)

The all-one word is displayed. Its score dominates the scores of omitted winners. `peak` is the logarithm of `largest`.

[`ones_data`](lean/Histories/Ones.lean#L32) · [`ones_label`](lean/Histories/Ones.lean#L75) · [`ones_score`](lean/Histories/Ones.lean#L78) · [`outside_large`](lean/Histories/Ones.lean#L96) · [`least_isLeast`](lean/Histories/Extrema.lean#L80) · [`peak_isGreatest`](lean/Histories/Extrema.lean#L85) · [`largest_isGreatest`](lean/Histories/Extrema.lean#L98) · [`largest_bounds`](lean/Histories/Extrema.lean#L117)

<a id="r7-2"></a>

### Example 7.2 · Different times of change

[`ex:four`](paper/main.tex#L1577) · [Audit](lean/Audit/Main.lean#L632)

Natural-number equalities are checked by kernel reduction. The extremal claims also use global bounds, so they do not rely on the omission of other rows. The table in the introduction shows a selection of rows only.

[`fixed_price`](lean/Histories/Boundary.lean#L23) · [`fixed_factor`](lean/Histories/Boundary.lean#L30) · [`example_prices`](lean/Histories/FourthRows.lean#L17) · [`example_values`](lean/Histories/FourthRows.lean#L31) · [`win_seven`](lean/Histories/FourthRows.lean#L21) · [`win_nine`](lean/Histories/FourthRows.lean#L26) · [`opening_paths`](lean/Histories/Boundary.lean#L33) · [`opening_blocks`](lean/Histories/Opening.lean#L29) · [`fourth_least`](lean/Histories/FourthRows.lean#L37) · [`fourth_largest`](lean/Histories/FourthRows.lean#L48) · [`seven_before`](lean/Histories/Changes.lean#L18) · [`fifth_price`](lean/Histories/Changes.lean#L31) · [`fifth_least`](lean/Histories/Changes.lean#L38) · [`opening_extra`](lean/Histories/Boundary.lean#L38) · [`adjacent_peaks`](lean/Histories/Changes.lean#L53) · [`changes_apart`](lean/Histories/Changes.lean#L76)

<a id="r7-3"></a>

### Proposition 7.3 · Shorter comparisons

[`prop:short`](paper/main.tex#L1633) · [Audit](lean/Audit/Main.lean#L666)

A tie with a shorter history rules out a record. At an individual start, a positive signed difference need not imply a record. The depth-twelve example from the earlier paper includes records at every nonempty proper prefix. The example at 23 is a tie.

[`direct_exclusion`](lean/Histories/Boundary.lean#L45) · [`proper_prefix`](lean/Histories/Edges.lean#L28) · [`loses_at_equal_length`](lean/Histories/EqualLength.lean#L21) · [`shorter_tie`](lean/Histories/Edges.lean#L35) · [`signed_endpoint`](lean/Histories/Signed.lean#L44) · [`signed_dominance`](lean/Histories/Signed.lean#L103) · [`signed_least`](lean/Histories/ShortTest.lean#L22) · [`signed_peak`](lean/Histories/ShortTest.lean#L30) · [`veto_iff`](lean/Histories/ShortTest.lean#L40) · [`single_endpoint`](lean/Histories/ShortTest.lean#L51) · [`infinitely_many_vetoes`](lean/Histories/ShortTest.lean#L64) · [`every_admissible`](lean/Histories/ShortTest.lean#L75)

<a id="r7-4"></a>

### Lemma 7.4 · A shortest witness

[`lem:shortest`](paper/main.tex#L1682) · [Audit](lean/Audit/Main.lean#L692)

Only the length is minimized. Lean first compares the clocks as natural numbers, so truncating subtraction cannot introduce negative exponents. The endpoint condition is part of `Witness` throughout. The starts 31 and 209 satisfy the strip and clock tests with distinct endpoints.

[`shortest_exists`](lean/Histories/Witness.lean#L20) · [`shortest_positive`](lean/Histories/Boundary.lean#L53) · [`witness_price`](lean/Histories/Witness.lean#L25) · [`shortest_strip`](lean/Histories/Witness.lean#L39) · [`relative_price`](lean/Histories/Witness.lean#L56) · [`shortest_clocks`](lean/Histories/Witness.lean#L94) · [`strip_alone`](lean/Histories/Edges.lean#L50)

<a id="r8-1"></a>

### Theorem 8.1 · Single-row algorithm

[`thm:row`](paper/main.tex#L1726) · [Audit](lean/Audit/Main.lean#L708)

Lean checks the recurrence, integrality, both decoding directions, trial counts, replay length sum and explicit integer bounds. The implementation `countedRow` charges one per primitive and tracks the maximum of all primitive results. Its output, exact count and bit bound are proved together in `counted_solver`. Loop control and bookkeeping are free in this model.

[`trace_spec`](lean/Histories/IntegerRow.lean#L48) · [`clock_exact`](lean/Histories/Solver.lean#L26) · [`trial_safe`](lean/Histories/Solver.lean#L95) · [`winning_bid`](lean/Histories/Solver.lean#L102) · [`next_exact`](lean/Histories/Solver.lean#L118) · [`row_exact`](lean/Histories/Solver.lean#L135) · [`row_increase`](lean/Histories/Solver.lean#L141) · [`decode`](lean/Histories/Decode.lean#L25) · [`decoded_iff`](lean/Histories/Decode.lean#L41) · [`row_translate`](lean/Histories/Columns.lean#L33) · [`readColumn_eq`](lean/Histories/Columns.lean#L44) · [`support_eq`](lean/Histories/Readout.lean#L35) · [`readLeast_eq`](lean/Histories/Readout.lean#L46) · [`readMaximum_eq`](lean/Histories/Tests.lean#L38) · [`read_factor`](lean/Histories/Readout.lean#L54) · [`count_trials`](lean/Histories/IntegerRow.lean#L53) · [`trace_length_bound`](lean/Histories/IntegerRow.lean#L58) · [`integer_sizes`](lean/Histories/BitSize.lean#L52) · [`counted_three`](lean/Histories/Meter.lean#L89) · [`counted_clock`](lean/Histories/Meter.lean#L103) · [`counted_bid`](lean/Histories/Meter.lean#L121) · [`sweep_out`](lean/Histories/Meter.lean#L136) · [`sweep_ops`](lean/Histories/Meter.lean#L148) · [`counted_next_out`](lean/Histories/Meter.lean#L159) · [`counted_next_ops`](lean/Histories/Meter.lean#L167) · [`counted_correct`](lean/Histories/Meter.lean#L172) · [`counted_exact`](lean/Histories/Meter.lean#L180) · [`counted_cubic`](lean/Histories/Meter.lean#L190) · [`high_bid`](lean/Histories/Registers.lean#L55) · [`high_row`](lean/Histories/Registers.lean#L114) · [`counted_bits`](lean/Histories/Registers.lean#L125) · [`counted_solver`](lean/Histories/Registers.lean#L132)

<a id="r8-2"></a>

### Corollary 8.2 · An integer comparison

[`cor:integer`](paper/main.tex#L1809) · [Audit](lean/Audit/Main.lean#L774)

This comparison takes the current minimum as input and computes one row at its next endpoint. Finding the current minimum is a separate task. The full Boolean sequences include the finite search over the indicated period.

[`veto_exact`](lean/Histories/Decode.lean#L53) · [`rise_test`](lean/Histories/Decode.lean#L69) · [`riseAt_iff`](lean/Histories/Tests.lean#L56) · [`dropAt_iff`](lean/Histories/Tests.lean#L60) · [`integer_rises`](lean/Histories/Tests.lean#L76) · [`rational_drops`](lean/Histories/Tests.lean#L79)
