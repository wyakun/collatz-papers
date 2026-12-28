# Verification index

## Scope

The [Lean development](lean/Weights.lean) gives proofs of all 33 numbered results in the [paper](paper/main.tex), using the explicit inputs below where indicated. Each entry links the paper's statement to the declarations that together prove it, including results from the companion projects.

| Results | Inputs used in their proofs |
|---|---|
| 21 results | None of I, S or L. These include [survival](#r1-4), [the lowest rate](#r1-5), [nonnegative gain levels](#r9-3) and [ordinary integer paths](#r9-4). |
| [1.1](#r1-1), [1.2](#r1-2), [1.3](#r1-3), [7.1](#r7-1), [7.2](#r7-2), [9.1](#r9-1), [9.2](#r9-2) | Only part of each result uses I. The entries below identify the independent parts. |
| [5.2](#r5-2), [5.3](#r5-3), [5.4](#r5-4), [5.5](#r5-5) | I supplies the finite arithmetic for the one-bit inequality. The renewal estimate and the critical moment follow in Lean. |
| [7.3](#r7-3) | I for the upper bound on arrivals, S and L for the lower bound on losses. |

The [statement audit](lean/Audit/Main.lean) records a SHA256 digest of each statement after normalizing whitespace and a separate digest of the complete TeX file after normalizing line endings. The [statement links](results/claims.tsv) and [axiom and input reports](results/axioms.tsv) are also available as tables.

| Input | Exact role |
|---|---|
| I | `Grid.Certificate` in [Arithmetic](lean/Weights/Arithmetic.lean) asserts the existence of a bounded table of natural numbers satisfying the two families of integer inequalities in Section 6. [Checks](lean/Weights/Checks.lean) derives the intermediate data. The [exact computation](checks/README.md) checks a witness outside Lean. The Lean kernel does not evaluate the whole table. |
| S | `Schlickewei23` in [Subspace/External](../fourier-rees/lean/Collatz/Subspace/External.lean). The two-dimensional Subspace Theorem in the specialized form used by the digit laws. |
| L | `BLS` in [Separation/External](../fourier-rees/lean/Collatz/Separation/External.lean). The large-height lower bound with exponent $4.116201$ for an integer linear form in $\log 2,\log 3,1$. |

S and L enter through the earlier loss theorem in Corollary 7.3 only. The [premise checks](lean/Audit/Contracts.lean) fix the input formulas and restate the principal conclusions. The [declaration scan](lean/Audit/Closure.lean) checks axiom dependencies including those of generated declarations visible in the imported environment. The same scan follows type references through project definitions and inductive constructors and checks that none of the three inputs is hidden behind a project definition in an article type. The [proof audit](checks/bodies.py) repeats the search with private project imports and additional edges from the bodies of theorems and opaque declarations. The [audit script](checks/audit.py) also checks the names of the declarations in whose types the three inputs occur explicitly. This last test includes the equivalence with the byte representation and the implication from the packed variant and does not replace inspection of the hypotheses. The build instructions are in the [article README](README.md).

## Notation

| Paper | Lean | Convention |
|---|---|---|
| $H_n$, record, $g$ | `B2.table`, `Histories.Win`, `Histories.margin` | The argument of the last two is an actual positive odd start. |
| $\mathcal X_n,\mathcal N_{n+1},\mu_n,f$ | `labels n`, `fresh n`, `mass n`, `Histories.atom` | The column at zero is empty. A nonlabel contributes zero. |
| $P,b(x)$ | `occurs`, `peak` | Count distinct starts on first appearance. |
| $\pi,\rho,\theta,\tau,p,s_c$ | `Rates.slope`, `Grid.rho`, `B2.theta`, `P`, `p`, `critical` | The letter P in Lean denotes the logarithmic ratio. |
| $u_n$, $\sqrt{n+1}$ | `Bridge.decay n`, `rt n` | The entropy rate is written using natural exponentials. |
| $S_n,L_i,D_m$ | `dur n x`, `level w i`, `dip w` | Count bits from zero. Duration omits the next forced one. |
| $\ell_j$ in Lemma 2.4, $v_-$, $15/431$ | `Clock.limit`, `Slow.minimalRate`, `Slow.point` | Integer duration bound, smallest asymptotic log gain and an attaining path. |
| $A_{q,r},G_j^*,\Delta(A)$ (Section 10) | `Slow.longWord`, `Slow.slowGain`, `Clock.slack` | A record of longest duration, the gain at that duration, and the deficit in quarter bits. |
| $A_n,B_{n+1},\mathcal L_n,J_n(s)$ | `board n`, `births n`, `loss n`, `jumpMoment s n` | The fresh terms are indexed by the preceding column. |
| $\mathcal K,\mathcal K_c^+$ | `tree`, `risingSet c` | Sets in `PadicInt 2` via the inverse parity address. |
| $v(q),\mathfrak h(q)$ | `rate`, `binaryEntropy` | Gain per odd step and entropy per bit. |
| $\mathcal F(v,c),\mathcal U(v),\mathcal G(v)$ | `rateLevel`, `rateUpper`, `largeGain` | Exact limit, limsup threshold and infinitely many exceedances including equality. |
| $\mathcal H^\theta$, $\mathcal H^g$ | `Measure.hausdorffMeasure`, `Measure.mkMetric` | Covers are by arbitrary sets with a diameter cost. |

The sets $E_\delta,E_*$ in Proposition 9.2 are `nearGain` and `upperGain`. The lemma `upperGain_eq` identifies its frequent inequalities with the limsup condition.

All constants in asymptotic comparisons are existential and the cutoff is eventual unless a range is displayed explicitly. Finite initial levels of an asymptotic estimate can be absorbed in the constant. Infinite sums over labels use summability or separate nonnegative finite-sum bounds. There is no assertion of a numerical threshold for eventual decrease, a positive integer on a rising path, or an exact Hausdorff gauge.

## Numbered results

<a id="r1-1"></a>

### Theorem 1.1 · All labels

[`thm:labels`](paper/main.tex#L170) · [Audit](lean/Audit/Main.lean#L9)

I for the upper bounds, convergence at the endpoint and the two-sided tails. The lower counts and divergence below the endpoint need no external input. `peak_greatest` identifies the supremum over every depth. The conditions on the two filtered finite sets are proved for real cutoffs.

[`occurs_pos`](lean/Weights/Arrival.lean#L67) · [`arrival_fresh`](lean/Weights/Arrival.lean#L35) · [`fresh_arrival`](lean/Weights/Arrival.lean#L40) · [`peak_greatest`](lean/Weights/Arrival.lean#L64) · [`seen_iff`](lean/Weights/Count.lean#L24) · [`heavy_iff`](lean/Weights/Count.lean#L27) · [`count_both`](lean/Weights/Count.lean#L79) · [`count_upper`](lean/Weights/Count.lean#L105) · [`count_lower`](lean/Weights/CountLower.lean#L45) · [`many_heavy`](lean/Weights/Labels.lean#L62) · [`label_count`](lean/Weights/Labels.lean#L72) · [`entropy_summable`](lean/Weights/Series.lean#L69) · [`new_band`](lean/Weights/Threshold.lean#L21) · [`top_diverges`](lean/Weights/Threshold.lean#L69) · [`series_threshold`](lean/Weights/Threshold.lean#L78) · [`tail_upper`](lean/Weights/Series.lean#L99) · [`tail_lower`](lean/Weights/Threshold.lean#L93) · [`critical_tails`](lean/Weights/Labels.lean#L85)

<a id="r1-2"></a>

### Theorem 1.2 · Infinite records

[`thm:paths`](paper/main.tex#L206) · [Audit](lean/Audit/Main.lean#L48)

I for the upper bound and critical nullity of the full tree. The full-dimensional subset, its critical nullity, the isometry, the statements on integers and the lower bound for the tree are unconditional. The infinite path law uses actual cylinders in the space of bits.

[`address_dist`](lean/Weights/Adic.lean#L66) · [`address_parity`](lean/Weights/Adic.lean#L88) · [`parity_address`](lean/Weights/Adic.lean#L95) · [`patch_diameter`](lean/Weights/Radii.lean#L68) · [`integer_tree`](lean/Weights/Integer.lean#L24) · [`rising_integer`](lean/Weights/Integer.lean#L41) · [`path_measure`](lean/Weights/PathMeasure.lean#L68) · [`PathLaw.rises`](lean/Weights/Dimension.lean#L64) · [`rising_dimension`](lean/Weights/Rising.lean#L114) · [`entropy_null`](lean/Weights/Null.lean#L60) · [`tree_dimension`](lean/Weights/Dimension.lean#L82) · [`stamps_strict`](lean/Weights/Interfaces.lean#L105) · [`infinite_ones`](lean/Weights/Interfaces.lean#L117) · [`remains_zero`](lean/Weights/Interfaces.lean#L301) · [`PathLaw.countable_zero`](lean/Weights/Interfaces.lean#L278)

<a id="r1-3"></a>

### Theorem 1.3 · Weighted records

[`thm:partition`](paper/main.tex#L235) · [Audit](lean/Audit/Main.lean#L81)

I for the full range. `near_transition` gives the same estimates on and to the right of a left neighbourhood of the transition without I. The positive limit uses no input. `Law` contains the lower estimate with a fixed advantage and the two sums over arrivals.

[`survive_Z`](lean/Weights/Duration.lean#L115) · [`identity`](lean/Weights/Entropy.lean#L47) · [`critical_eq`](lean/Weights/Entropy.lean#L51) · [`scale_rpow`](lean/Weights/Entropy.lean#L104) · [`band_lower`](lean/Weights/Left.lean#L85) · [`left_law`](lean/Weights/Left.lean#L112) · [`critical_law`](lean/Weights/Partition.lean#L40) · [`right_law`](lean/Weights/Partition.lean#L48) · [`near_transition`](lean/Weights/Shoulder.lean#L89) · [`right_limit`](lean/Weights/Partition.lean#L57) · [`partition`](lean/Weights/Partition.lean#L72) · [`joint_near`](lean/Weights/Conclusions.lean#L47) · [`joint_laws`](lean/Weights/Conclusions.lean#L42) · [`gap_product`](lean/Weights/Interfaces.lean#L69) · [`survive_geometric`](lean/Weights/Interfaces.lean#L85)

<a id="r1-4"></a>

### Theorem 1.4 · Survival

[`thm:survival`](paper/main.tex#L264) · [Audit](lean/Audit/Main.lean#L114)

No inputs. `survive` is the probability for geometric gaps. The product-space events have an extra initial factor of $q$. Positive survival above the transition is a statement about one infinite intersection.

[`cyl_mass`](lean/Weights/Coins.lean#L106) · [`hit_iff`](lean/Weights/Run.lean#L46) · [`hit_unique`](lean/Weights/Run.lean#L58) · [`run_mono`](lean/Weights/Run.lean#L99) · [`run_mass`](lean/Weights/Duration.lean#L59) · [`survive_tends`](lean/Weights/Duration.lean#L85) · [`negative_survival`](lean/Weights/Negative.lean#L56) · [`center_lower`](lean/Weights/CenterLower.lean#L84) · [`center_upper`](lean/Weights/CenterUpper.lean#L109) · [`positive_survival`](lean/Weights/Positive.lean#L48) · [`central_survival`](lean/Weights/Conclusions.lean#L81) · [`full_gap_cylinder`](lean/Weights/Interfaces.lean#L95) · [`run_div_bias`](lean/Weights/Interfaces.lean#L297)

<a id="r1-5"></a>

### Theorem 1.5 · The lowest gain rate

[`thm:slow`](paper/main.tex#L278) · [Audit](lean/Audit/Main.lean#L143)

No inputs. The fraction is an actual 2-adic integer and has no natural-number representative. Its gaps start with $2$ and then repeat the block $(2,1,2,4)$. `Slow.advantage_exact` tests every real cutoff at each depth from five onwards. Even the set where the lower limit is minimal has Hausdorff dimension zero. See the two propositions in Section 10.

[`Clock.sharp_duration`](lean/Weights/Clock.lean#L239) · [`Slow.four_gaps`](lean/Weights/Attain.lean#L51) · [`Slow.blocks`](lean/Weights/Attain.lean#L73) · [`Slow.align`](lean/Weights/Attain.lean#L112) · [`Slow.block_record`](lean/Weights/Slow.lean#L47) · [`Slow.point_eq`](lean/Weights/Slow.lean#L30) · [`Slow.point_bits`](lean/Weights/Slow.lean#L34) · [`Slow.point_boundary`](lean/Weights/Slow.lean#L53) · [`Slow.point_survives`](lean/Weights/Slow.lean#L62) · [`Slow.advantage_exact`](lean/Weights/Slow.lean#L85) · [`Slow.point_pattern`](lean/Weights/Slow.lean#L99) · [`Slow.minimal_neg`](lean/Weights/Slow.lean#L117) · [`Slow.all_times`](lean/Weights/Slow.lean#L124) · [`Slow.rate_floor`](lean/Weights/Slow.lean#L130) · [`Slow.point_rate`](lean/Weights/Slow.lean#L142) · [`Slow.minimal_level`](lean/Weights/Slow.lean#L157) · [`Slow.least_rate`](lean/Weights/Slow.lean#L160) · [`Slow.min_rate`](lean/Weights/Slow.lean#L168) · [`Slow.loss_range`](lean/Weights/Slow.lean#L171) · [`Slow.point_not_nat`](lean/Weights/Slow.lean#L187) · [`Clock.near_minimum`](lean/Weights/SlowDimension.lean#L74) · [`Clock.slowest_null`](lean/Weights/SlowDimension.lean#L105) · [`Clock.slowest_dimension`](lean/Weights/SlowDimension.lean#L110) · [`Clock.min_dimension`](lean/Weights/SlowDimension.lean#L121) · [`Slow.exact_actual`](lean/Weights/OptimalCut.lean#L71) · [`Slow.slowest_nonempty`](lean/Weights/OptimalCut.lean#L86)

<a id="r2-1"></a>

### Lemma 2.1 · Coding and inheritance

[`lem:finite`](paper/main.tex#L351) · [Audit](lean/Audit/Main.lean#L198)

No inputs. Use the earlier coding, table and inheritance results on actual starts. `duration_slice` identifies the starts at a fixed duration and threshold with the earlier record filter.

[`Histories.offset_sum`](../optimal-histories/lean/Histories/WordValues.lean#L36) · [`Histories.bias_word`](../optimal-histories/lean/Histories/WordValues.lean#L50) · [`Histories.word_record`](../optimal-histories/lean/Histories/WordValues.lean#L65) · [`Histories.code_iff`](../optimal-histories/lean/Histories/Code.lean#L85) · [`Histories.periods`](../optimal-histories/lean/Histories/Periods.lean#L60) · [`Histories.maxima`](../optimal-histories/lean/Histories/FullRows.lean#L19) · [`Histories.row_unique`](../optimal-histories/lean/Histories/Rows.lean#L141) · [`Histories.margin_bounds`](../optimal-histories/lean/Histories/Representative.lean#L52) · [`Histories.margin_anti`](../optimal-histories/lean/Histories/Representative.lean#L69) · [`Histories.duration_bound`](../optimal-histories/lean/Histories/ClockBound.lean#L43) · [`Histories.displayed_iff`](../optimal-histories/lean/Histories/FullRows.lean#L28) · [`retained_iff`](lean/Weights/Coding.lean#L22) · [`margin_eq`](lean/Weights/Coding.lean#L30) · [`selected_zero`](lean/Weights/Coding.lean#L58) · [`duration_slice`](lean/Weights/Coding.lean#L62) · [`word_margin`](lean/Weights/Interfaces.lean#L23) · [`same_word`](lean/Weights/Interfaces.lean#L36) · [`winning_representative`](lean/Weights/Interfaces.lean#L45) · [`unique_record_class`](lean/Weights/Interfaces.lean#L30) · [`parent_same`](lean/Weights/Interfaces.lean#L52) · [`same_row_word`](lean/Weights/Interfaces.lean#L57) · [`Histories.word_endpoint`](../optimal-histories/lean/Histories/WordValues.lean#L58) · [`Histories.Win.prefix`](../optimal-histories/lean/Histories/Rows.lean#L153)

<a id="r2-2"></a>

### Lemma 2.2 · Children of a record

[`lem:children`](paper/main.tex#L416) · [Audit](lean/Audit/Main.lean#L247)

No inputs. The bounds for missing children use zero advantage. The sparse bound is expressed as a bound on the number of positive lifts below a dyadic cutoff. `neighbour` locates a fresh child when the old label is used.

[`Histories.child_unique`](../optimal-histories/lean/Histories/Parent.lean#L63) · [`Histories.earlier_child`](../optimal-histories/lean/Histories/Siblings.lean#L81) · [`Histories.paired_child`](../optimal-histories/lean/Histories/Siblings.lean#L107) · [`Histories.lift_mod`](../optimal-histories/lean/Histories/Parent.lean#L85) · [`Histories.sparse_card`](../optimal-histories/lean/Histories/Sparse.lean#L20) · [`lifting`](lean/Weights/Children.lean#L22) · [`siblings`](lean/Weights/Children.lean#L58) · [`earlier_margin`](lean/Weights/Children.lean#L74) · [`neighbour`](lean/Weights/Children.lean#L81) · [`child_nonneg`](lean/Weights/Interfaces.lean#L136) · [`child_order`](lean/Weights/Interfaces.lean#L143) · [`childValue_eq`](lean/Weights/Interfaces.lean#L127) · [`child_pairs`](lean/Weights/Interfaces.lean#L154) · [`realized_child_value`](lean/Weights/Interfaces.lean#L173) · [`split_child`](lean/Weights/Interfaces.lean#L161)

<a id="r2-3"></a>

### Proposition 2.3 · New labels

[`prop:compare`](paper/main.tex#L456) · [Audit](lean/Audit/Main.lean#L280)

No inputs. The formal depth is $n+1$ with $n>0$. This restriction excludes the first layer, where the inverse-power upper bound can fail.

[`new_lower`](lean/Weights/Compare.lean#L20) · [`chosen_charge`](lean/Weights/Compare.lean#L34) · [`group_compare`](lean/Weights/Compare.lean#L41) · [`fresh_price`](lean/Weights/Compare.lean#L66) · [`children_sum`](lean/Weights/New.lean#L80) · [`admitted_lower`](lean/Weights/Compare.lean#L77) · [`admitted_upper`](lean/Weights/Compare.lean#L93) · [`inverse_upper`](lean/Weights/New.lean#L90)

<a id="r2-4"></a>

### Lemma 2.4 · Duration

[`lem:clock`](paper/main.tex#L496) · [Audit](lean/Audit/Main.lean#L299)

No inputs. The invariant uses the scaled numerator and both refinements at every prefix. The duration bound is attained after integer rounding at every positive depth.

[`Clock.end_two`](lean/Weights/Clock.lean#L21) · [`Clock.two_floor`](lean/Weights/Clock.lean#L26) · [`Clock.four_floor`](lean/Weights/Clock.lean#L35) · [`Clock.short_step`](lean/Weights/Clock.lean#L76) · [`Clock.long_step`](lean/Weights/Clock.lean#L115) · [`Clock.initial`](lean/Weights/Clock.lean#L159) · [`Clock.PhaseOne.next`](lean/Weights/Clock.lean#L163) · [`Clock.PhaseTwo.next`](lean/Weights/Clock.lean#L174) · [`Clock.PhaseThree.next`](lean/Weights/Clock.lean#L183) · [`Clock.PhaseFour.next`](lean/Weights/Clock.lean#L189) · [`Clock.PhaseOne.round`](lean/Weights/Clock.lean#L206) · [`Clock.PhaseOne.span`](lean/Weights/Clock.lean#L213) · [`Clock.uniform`](lean/Weights/Clock.lean#L245) · [`Clock.sharp_duration`](lean/Weights/Clock.lean#L239) · [`Clock.through_thirteen`](lean/Weights/Clock.lean#L250) · [`Histories.Win.prefix`](../optimal-histories/lean/Histories/Rows.lean#L153) · [`Slow.maximal_time`](lean/Weights/AllDepths.lean#L111) · [`Slow.all_prefix`](lean/Weights/OptimalCut.lean#L54)

<a id="r3-1"></a>

### Proposition 3.1 · Continuation

[`prop:continuation`](paper/main.tex#L632) · [Audit](lean/Audit/Main.lean#L338)

No inputs. The estimate applies to initial intercepts including zero and all lengths. The starting time is excluded from the weak intercept test.

[`low_bound`](lean/Weights/Splitting.lean#L68) · [`bottom_bound`](lean/Weights/Splitting.lean#L107) · [`stay_critical`](lean/Weights/CenterUpper.lean#L24) · [`minimum_split`](lean/Weights/CenterUpper.lean#L30) · [`continuation`](lean/Weights/CenterUpper.lean#L50) · [`survive_bits`](lean/Weights/CenterUpper.lean#L104) · [`center_upper`](lean/Weights/CenterUpper.lean#L109)

<a id="r3-2"></a>

### Proposition 3.2 · Negative drift

[`prop:negative`](paper/main.tex#L659) · [Audit](lean/Audit/Main.lean#L355)

No inputs. A finite-block contraction is iterated under any strict negative drift. At zero input it gives exponential decay already for the event with the weak intercept test.

[`mg_small`](lean/Weights/MomentGen.lean#L26) · [`descending`](lean/Weights/Descending.lean#L26) · [`Down.contract`](lean/Weights/Descending.lean#L85) · [`Down.killed`](lean/Weights/Killed.lean#L55) · [`negative_survival`](lean/Weights/Negative.lean#L56) · [`Down.exp_live`](lean/Weights/Negative.lean#L21)

<a id="r3-3"></a>

### Proposition 3.3 · A left neighbourhood

[`prop:near`](paper/main.tex#L699) · [Audit](lean/Audit/Main.lean#L370)

No inputs. The left neighbourhood is obtained from the weak barrier with a variable exponent. The partial law is then combined with the two laws at and above the transition.

[`B2.Band.critical_lower`](../critical-records/lean/Records/BandLower.lean#L91) · [`band_exists`](lean/Weights/Left.lean#L68) · [`band_lower`](lean/Weights/Left.lean#L85) · [`near_transition`](lean/Weights/Shoulder.lean#L89) · [`mild_tilt`](lean/Weights/Rising.lean#L31)

<a id="r3-4"></a>

### Corollary 3.4 · A dimension bound without the computation

[`cor:subunit`](paper/main.tex#L718) · [Audit](lean/Audit/Main.lean#L383)

No inputs. A split by duration works uniformly for every power at or above the same exponent strictly between $\theta$ and $s_c/(1+p)$. The rational comparison with $29/30$ is also formalized. The earlier fair-bit bound is included for comparison.

[`labels_card`](lean/Weights/Elementary.lean#L20) · [`price_split`](lean/Weights/Elementary.lean#L65) · [`split_duration`](lean/Weights/Elementary.lean#L80) · [`left_exponential`](lean/Weights/Elementary.lean#L92) · [`by_length`](lean/Weights/Elementary.lean#L102) · [`duration_exponential`](lean/Weights/Elementary.lean#L134) · [`p_lower`](lean/Weights/Elementary.lean#L27) · [`critical_upper`](lean/Weights/Elementary.lean#L43) · [`elementaryBound_lt`](lean/Weights/Elementary.lean#L58) · [`elementary_laws`](lean/Weights/Elementary.lean#L156) · [`inverse_of_Z`](lean/Weights/Subunit.lean#L66) · [`null_of_Z`](lean/Weights/Null.lean#L34) · [`dimension_elementary`](lean/Weights/Elementary.lean#L179) · [`fair_exp`](lean/Weights/Subunit.lean#L24) · [`weighted_fair`](lean/Weights/Subunit.lean#L36) · [`exponential_range`](lean/Weights/Subunit.lean#L47) · [`subunit`](lean/Weights/Subunit.lean#L88) · [`dimension_strict`](lean/Weights/Subunit.lean#L104)

<a id="r4-1"></a>

### Lemma 4.1 · Cost at a cut

[`lem:rival`](paper/main.tex#L805) · [Audit](lean/Audit/Main.lean#L422)

No inputs. A competing string can start at any nonnegative integer, as in [the definition of a rival](../critical-records/lean/Records/BandTransport.lean#L25). The companion comparison bounds the integer shift and recovers the suffix. The shifted probabilities are estimated at the central bias and above it separately.

[`B2.Band.rival_length`](../critical-records/lean/Records/BandTransport.lean#L33) · [`B2.Band.rival_image`](../critical-records/lean/Records/BandTransport.lean#L69) · [`B2.Band.shifts_card`](../critical-records/lean/Records/BandTransport.lean#L59) · [`B2.Band.rival_mass`](../critical-records/lean/Records/BandCost.lean#L55) · [`Up.im_cost`](lean/Weights/Rivals.lean#L24) · [`Up.rival_bound`](lean/Weights/Rivals.lean#L38) · [`Up.threats_bound`](lean/Weights/Rivals.lean#L97) · [`B2.num_injective`](../critical-records/lean/Records/Numerator.lean#L91) · [`B2.Band.shift_length`](../critical-records/lean/Records/BandShift.lean#L42) · [`B2.Band.shift_range`](../critical-records/lean/Records/BandShift.lean#L54) · [`B2.Band.shift_ratio`](../critical-records/lean/Records/BandShift.lean#L83) · [`B2.Band.shift_floor`](../critical-records/lean/Records/BandShift.lean#L121) · [`B2.Band.shift_displacement`](../critical-records/lean/Records/BandShift.lean#L143)

<a id="r4-2"></a>

### Lemma 4.2 · A sum over counts

[`lem:charge`](paper/main.tex#L826) · [Audit](lean/Audit/Main.lean#L451)

No inputs. The duration is held fixed while summing over counts. The shift `extra L` is $4L$. The finite truncation gives one positive margin for all sufficiently large depths.

[`B2.Band.jump_at_end`](../critical-records/lean/Records/Election.lean#L119) · [`Change.weight`](lean/Weights/Transport.lean#L63) · [`Change.represented_cost`](lean/Weights/Transport.lean#L111) · [`many_hits`](lean/Weights/Charge.lean#L21) · [`charge`](lean/Weights/Charge.lean#L56) · [`fee_sum`](lean/Weights/Charge.lean#L40) · [`bill_le`](lean/Weights/Charge.lean#L89) · [`charged_lower`](lean/Weights/Charge.lean#L111) · [`center_pay`](lean/Weights/CenterLower.lean#L26) · [`center_lower`](lean/Weights/CenterLower.lean#L84) · [`Up.enough_bill`](lean/Weights/FreeEnd.lean#L84) · [`Up.paid`](lean/Weights/Positive.lean#L20) · [`B2.Band.clean_code`](../critical-records/lean/Records/BandCode.lean#L86)

<a id="r5-1"></a>

### Lemma 5.1 · Realized states

[`lem:real`](paper/main.tex#L998) · [Audit](lean/Audit/Main.lean#L480)

No inputs. `realized_start` handles the actual iterates. The transfer only needs the existence of a starting residue for the finite bit string. `Slow.last_failure` gives a record of fourteen gaps for which the test fails at time 29. The uniform starting time 30 is therefore optimal. The endpoint is included.

[`table_double`](lean/Weights/Realized.lean#L24) · [`step_residue`](lean/Weights/Realized.lean#L46) · [`route_bits`](lean/Weights/Realized.lean#L60) · [`odd_table`](lean/Weights/Realized.lean#L80) · [`bit_table`](lean/Weights/Realized.lean#L99) · [`realized`](lean/Weights/Realized.lean#L119) · [`realized_start`](lean/Weights/Passage.lean#L19) · [`later`](lean/Weights/Realized.lean#L68) · [`Slow.boundary_fails`](lean/Weights/OptimalCut.lean#L22) · [`Slow.last_failure`](lean/Weights/OptimalCut.lean#L35)

<a id="r5-2"></a>

### Lemma 5.2 · One-bit inequality

[`lem:barrier`](paper/main.tex#L1025) · [Audit](lean/Audit/Main.lean#L503)

I. The tests are finite natural-number comparisons. The passage to rational bounds, exact grid membership, extension to unbounded heights and construction of the real potential are all proved. `Grid.Valid` is an intermediate structure constructed from I. A separate equivalence connects the flat byte stream and the row comparisons. Bounds for the main integer sums hold for every table of the specified type. [packet.py](checks/packet.py) generates additional kernel proofs of all 23,177 header entries. The minimal exact binary scale $2^{29}$ at depth 13, integer rounding at any sufficient scale, the inverse residue enumeration and the strict cutoff comparison are proved without I. The two-cell rule, the paired cutoff, uniqueness of the empty column, rounding with slack and both directions of the byte and 22-bit encoding are separate theorems. `Grid.packed_suffices` concludes I from passing the shorter integer check. At $u=61$ the test is exactly at equality in row 256 for $a=3,4$. Both pass in row 257. `Grid.equality_boundary` checks the two sides of this cutoff. `Grid.split_check` justifies the independent quotient-and-remainder test. `Grid.streamed_check` matches the sequential 22-bit reader with the mathematical inequalities. `Grid.reported_layout` converts the reported field count to bytes and padding without proving the count itself. The raw counts, minima and hashes of particular computations are external.

[`Grid.width`](lean/Weights/Numbers.lean#L31) · [`Grid.p_upper`](lean/Weights/Numbers.lean#L67) · [`Grid.ceilRoot_iff`](lean/Weights/Arithmetic.lean#L34) · [`Grid.pre_witness`](lean/Weights/Flooring.lean#L19) · [`Grid.Checked.valid`](lean/Weights/Checks.lean#L74) · [`Grid.build_data`](lean/Weights/Checks.lean#L95) · [`Grid.lower_bound`](lean/Weights/Finite.lean#L64) · [`Grid.U_rec`](lean/Weights/Potential.lean#L72) · [`Grid.grid_cost`](lean/Weights/Low.lean#L104) · [`Grid.band_bound`](lean/Weights/High.lean#L29) · [`Grid.high_bound`](lean/Weights/High.lean#L59) · [`Grid.high_cost`](lean/Weights/High.lean#L77) · [`Grid.one_step`](lean/Weights/Drift.lean#L68) · [`Grid.barrier`](lean/Weights/Drift.lean#L85) · [`barrier_exists`](lean/Weights/Drift.lean#L104) · [`Grid.decode_encode`](lean/Weights/Bytes.lean#L108) · [`Grid.keep_iff`](lean/Weights/Wire.lean#L49) · [`Grid.allowable_iff`](lean/Weights/Wire.lean#L59) · [`Grid.direct_iff`](lean/Weights/Wire.lean#L97) · [`Grid.direct_equivalence`](lean/Weights/Wire.lean#L129) · [`Grid.pre_limit`](lean/Weights/Bounds.lean#L41) · [`Grid.multiplier_bounds`](lean/Weights/Bounds.lean#L82) · [`Grid.arithmetic_limits`](lean/Weights/Bounds.lean#L121) · [`Grid.cutoff_limits`](lean/Weights/Bounds.lean#L126) · [`Grid.rounded_iff`](lean/Weights/Packet.lean#L20) · [`Grid.entryTest_iff`](lean/Weights/Packet.lean#L51) · [`Grid.atWord_eq`](lean/Weights/Packet.lean#L72) · [`Grid.packet_correct`](lean/Weights/Packet.lean#L82) · [`Grid.table_nat`](lean/Weights/Exact.lean#L63) · [`Grid.floorTable_exact`](lean/Weights/Exact.lean#L127) · [`Grid.pre_exact`](lean/Weights/Exact.lean#L135) · [`Grid.replay_exact`](lean/Weights/Exact.lean#L140) · [`Grid.reverse_iff`](lean/Weights/Reverse.lean#L48) · [`Grid.reverse_eq`](lean/Weights/Reverse.lean#L80) · [`Grid.reverse_keep`](lean/Weights/Reverse.lean#L107) · [`Grid.reverse_edge`](lean/Weights/Reverse.lean#L141) · [`Grid.reverse_unit`](lean/Weights/Reverse.lean#L153) · [`Grid.table_double_eq`](lean/Weights/PairedCuts.lean#L22) · [`Grid.threshold_mono`](lean/Weights/PairedCuts.lean#L69) · [`Grid.threshold_pair`](lean/Weights/PairedCuts.lean#L100) · [`Grid.active_pair`](lean/Weights/PairedCuts.lean#L109) · [`Grid.active_left`](lean/Weights/PairedCuts.lean#L76) · [`Grid.active_up`](lean/Weights/PairedCuts.lean#L120) · [`Grid.outlay_zero`](lean/Weights/PairedCuts.lean#L113) · [`Grid.keep_38`](lean/Weights/PairedCuts.lean#L126) · [`Grid.short_iff`](lean/Weights/Short.lean#L52) · [`Grid.shorten_valid`](lean/Weights/Short.lean#L115) · [`Grid.serial_bounds`](lean/Weights/Packed.lean#L54) · [`Grid.serial_injective`](lean/Weights/Packed.lean#L67) · [`Grid.serial_onto`](lean/Weights/Packed.lean#L79) · [`Grid.code22_lt`](lean/Weights/Packed.lean#L141) · [`Grid.parse22_code22`](lean/Weights/Packed.lean#L144) · [`Grid.packed_iff`](lean/Weights/Packed.lean#L150) · [`Grid.packed_suffices`](lean/Weights/Packed.lean#L159) · [`Grid.mesh_succ`](lean/Weights/Geometry.lean#L27) · [`Grid.big_step`](lean/Weights/Geometry.lean#L51) · [`Grid.hits_two`](lean/Weights/Geometry.lean#L76) · [`Grid.hits_close`](lean/Weights/Geometry.lean#L65) · [`Grid.above_edge`](lean/Weights/Geometry.lean#L92) · [`Grid.hits_empty_above`](lean/Weights/Geometry.lean#L110) · [`Grid.bound_hits`](lean/Weights/Geometry.lean#L136) · [`Grid.table_nat_sharp`](lean/Weights/Exact.lean#L48) · [`Grid.floorTable_exact_sharp`](lean/Weights/Exact.lean#L88) · [`Grid.depth_thirteen`](lean/Weights/Exact.lean#L131) · [`Grid.keep_29`](lean/Weights/PairedCuts.lean#L141) · [`Clock.backward_ok`](lean/Weights/ClockExample.lean#L50) · [`Clock.example_orbit`](lean/Weights/ClockExample.lean#L102) · [`Clock.cut_sound`](lean/Weights/ClockExample.lean#L83) · [`Clock.cut13`](lean/Weights/ClockExample.lean#L106) · [`Clock.cut12`](lean/Weights/ClockExample.lean#L109) · [`Clock.example_win`](lean/Weights/ClockExample.lean#L116) · [`Clock.example_label`](lean/Weights/ClockExample.lean#L130) · [`Clock.example_height`](lean/Weights/ClockExample.lean#L136) · [`Clock.scale_minimal`](lean/Weights/ClockExample.lean#L141) · [`Grid.last_column_value`](lean/Weights/Extremes.lean#L114) · [`Grid.table_second`](lean/Weights/Extremes.lean#L144) · [`Grid.active_last_iff`](lean/Weights/Extremes.lean#L231) · [`Grid.field_window`](lean/Weights/RoundTrip.lean#L20) · [`Grid.code22_parse22`](lean/Weights/RoundTrip.lean#L60) · [`Grid.encode_decode`](lean/Weights/RoundTrip.lean#L89) · [`Slow.example_word`](lean/Weights/OptimalCut.lean#L58) · [`Grid.omitted_column`](lean/Weights/GridBoundary.lean#L20) · [`Grid.cut23`](lean/Weights/GridBoundary.lean#L35) · [`Grid.value23`](lean/Weights/GridBoundary.lean#L37) · [`Grid.equality_boundary`](lean/Weights/GridBoundary.lean#L44) · [`Grid.equality_boundary29`](lean/Weights/GridBoundary.lean#L60) · [`Grid.split_quotient`](lean/Weights/GridSplit.lean#L25) · [`Grid.splitCap_iff`](lean/Weights/GridSplit.lean#L30) · [`Grid.split_allowable`](lean/Weights/GridSplit.lean#L48) · [`Grid.split_limits`](lean/Weights/GridSplit.lean#L52) · [`Grid.floor29_bound`](lean/Weights/GridSplit.lean#L67) · [`Grid.floor29_limits`](lean/Weights/GridSplit.lean#L78) · [`Grid.active29`](lean/Weights/GridSplit.lean#L89) · [`Grid.split_check`](lean/Weights/GridSplit.lean#L100) · [`Grid.read_span`](lean/Weights/GridReader.lean#L33) · [`Grid.fill_octets`](lean/Weights/GridReader.lean#L40) · [`Grid.read_buffer`](lean/Weights/GridReader.lean#L45) · [`Grid.read_field`](lean/Weights/GridReader.lean#L51) · [`Grid.padding`](lean/Weights/GridReader.lean#L61) · [`Grid.streamed_eq`](lean/Weights/GridReader.lean#L71) · [`Grid.streamed_check`](lean/Weights/GridReader.lean#L75) · [`Grid.position_bound`](lean/Weights/GridReader.lean#L83) · [`Grid.reported_layout`](lean/Weights/GridReader.lean#L94)

<a id="r5-3"></a>

### Lemma 5.3 · Contraction at the crossing

[`lem:contract`](paper/main.tex#L1053) · [Audit](lean/Audit/Main.lean#L712)

I for existence. Abstract results first take a barrier and then a kernel. `crossing_kernel` combines the infinite-series bound, summability and the pointwise bound. The polynomial bound on individual terms is used for the shifted convolution.

[`Barrier.stopped_sum`](lean/Weights/Stopped.lean#L141) · [`stopped_flow_sum`](lean/Weights/Reserve.lean#L67) · [`kernelCost_pos`](lean/Weights/Reserve.lean#L77) · [`stopped_flow_le`](lean/Weights/Reserve.lean#L85) · [`Barrier.stopped_boost`](lean/Weights/Reserve.lean#L114) · [`Barrier.bound_sum`](lean/Weights/Contract.lean#L49) · [`Barrier.toKernel`](lean/Weights/Contract.lean#L60) · [`Kernel.renewal`](lean/Weights/Contract.lean#L95) · [`renewal_exists`](lean/Weights/Contract.lean#L108) · [`crossing_kernel`](lean/Weights/Passage.lean#L30)

<a id="r5-4"></a>

### Proposition 5.4 · Terminal level and depth

[`prop:endpoint`](paper/main.tex#L1110) · [Audit](lean/Audit/Main.lean#L735)

I. The exponent for the minimum is chosen before the terminal tilt. For the original strings the first 30 bits are separated and all possible residues are summed over. No independence of the starting residue from the suffix is assumed.

[`Renewal.tilted`](lean/Weights/Survival.lean#L77) · [`Tilted.survival`](lean/Weights/Survival.lean#L128) · [`Tilted.endpoint`](lean/Weights/Survival.lean#L146) · [`transfer`](lean/Weights/Transfer.lean#L42) · [`Tilted.uniform`](lean/Weights/Transfer.lean#L79) · [`sharp_endpoint`](lean/Weights/Transfer.lean#L114) · [`terminal_laws`](lean/Weights/Passage.lean#L61) · [`plunged_as_completed`](lean/Weights/Interfaces.lean#L254)

<a id="r5-5"></a>

### Theorem 5.5 · Critical moment

[`thm:moment`](paper/main.tex#L1169) · [Audit](lean/Audit/Main.lean#L754)

I. The minimum includes time zero. `draw` includes the factor $\log 3$. `critical_moment` treats every $n\ge30$. `all_moments` covers the remaining initial depths. The same positive exponent works for all the indicated terminal tilts. `all_moments_explicit` gives the power of two and both logarithmic factors in the paper's normalization.

[`dip_iff`](lean/Weights/Slices.lean#L23) · [`draw_both`](lean/Weights/Moments.lean#L37) · [`plunged_price`](lean/Weights/Slices.lean#L95) · [`slices`](lean/Weights/Tails.lean#L51) · [`joint`](lean/Weights/Tails.lean#L85) · [`moment_joint`](lean/Weights/Moments.lean#L43) · [`row_sum`](lean/Weights/Moments.lean#L53) · [`critical_moment`](lean/Weights/Moments.lean#L71) · [`all_moments`](lean/Weights/Passage.lean#L74) · [`all_moments_explicit`](lean/Weights/Interfaces.lean#L306)

<a id="r6-1"></a>

### Proposition 6.1 · Residue dependence

[`prop:scalar`](paper/main.tex#L1510) · [Audit](lean/Audit/Main.lean#L777)

No inputs. The admissible states need not all be reachable. Any barrier with the stated saving has two different values at a common height on the four indicated residues. The comparison of the piecewise linear function holds on the entire interval. Its exact minimal slack is attained at 384. The height test for the four dyadic residues is proved by induction for all depths. The assertion makes no claim that this particular grid or size of witness is necessary.

[`Scalar.profile`](lean/Weights/Scalar.lean#L18) · [`Scalar.covered`](lean/Weights/Scalar.lean#L36) · [`Scalar.tent`](lean/Weights/Scalar.lean#L41) · [`Scalar.point`](lean/Weights/Scalar.lean#L43) · [`Scalar.tent_zero`](lean/Weights/Scalar.lean#L45) · [`Scalar.tent_top`](lean/Weights/Scalar.lean#L50) · [`Scalar.tent_mid`](lean/Weights/Scalar.lean#L55) · [`Scalar.tent_bounds`](lean/Weights/Scalar.lean#L60) · [`Scalar.margin`](lean/Weights/Scalar.lean#L66) · [`Scalar.margin_eq`](lean/Weights/Scalar.lean#L79) · [`Scalar.tent_cost`](lean/Weights/Scalar.lean#L88) · [`Scalar.price_floor`](lean/Weights/Scalar.lean#L92) · [`Scalar.numerator`](lean/Weights/Scalar.lean#L100) · [`Scalar.precedes`](lean/Weights/Scalar.lean#L102) · [`Scalar.dyadic`](lean/Weights/Scalar.lean#L116) · [`Scalar.small`](lean/Weights/Scalar.lean#L140) · [`Scalar.middle`](lean/Weights/Scalar.lean#L146) · [`Scalar.up_small`](lean/Weights/Scalar.lean#L152) · [`Scalar.up_middle`](lean/Weights/Scalar.lean#L159) · [`Scalar.sites`](lean/Weights/Scalar.lean#L166) · [`Scalar.residue_needed`](lean/Weights/Scalar.lean#L170)

<a id="r7-1"></a>

### Corollary 7.1 · Variation and limiting support

[`cor:variation`](paper/main.tex#L1640) · [Audit](lean/Audit/Main.lean#L822)

I for the summability and convergence assertions at and above the endpoint. Pointwise stabilization and divergence below it are unconditional. The limiting support is tested on actual natural numbers embedded in the 2-adics. The weaker range starting at an exponent strictly below $s_c/(1+p)$ is unconditional, with the same power in the two support estimates.

[`Histories.stable_mass`](../optimal-histories/lean/Histories/Stability.lean#L111) · [`total_variation`](lean/Weights/Powers.lean#L36) · [`mass_convergence`](lean/Weights/Powers.lean#L118) · [`power_variation`](lean/Weights/Powers.lean#L122) · [`set_variation`](lean/Weights/Powers.lean#L126) · [`support_eventual`](lean/Weights/Support.lean#L24) · [`support_convergence`](lean/Weights/Support.lean#L51) · [`diverging_mass`](lean/Weights/Threshold.lean#L59) · [`unrestricted_variation`](lean/Weights/Subunit.lean#L112) · [`sum_abs_mass`](lean/Weights/Interfaces.lean#L196) · [`sum_change`](lean/Weights/Interfaces.lean#L206) · [`elementary_laws`](lean/Weights/Elementary.lean#L156)

<a id="r7-2"></a>

### Proposition 7.2 · Mean jumps and arrivals

[`prop:jumps`](paper/main.tex#L1691) · [Audit](lean/Audit/Main.lean#L849)

I for the full range of orders. The factorization, the jump estimate given a law and the band identity are unconditional. The one-step formula is over the complete ternary period. The factor of two uses a coefficient weighted among all starts.

[`Histories.board_tsum`](../optimal-histories/lean/Histories/Variation.lean#L26) · [`jump_factor`](lean/Weights/Jumps.lean#L29) · [`marked_bounds`](lean/Weights/Jumps.lean#L47) · [`Law.jumps`](lean/Weights/Jumps.lean#L68) · [`cancellation`](lean/Weights/Jumps.lean#L82) · [`order_one`](lean/Weights/Entropy.lean#L109) · [`mean_eq`](lean/Weights/Jumps.lean#L89) · [`birth_eq`](lean/Weights/Birth.lean#L28) · [`all_births`](lean/Weights/Birth.lean#L54) · [`band_ratio`](lean/Weights/BandRatio.lean#L23) · [`Law.jump_law`](lean/Weights/Conclusions.lean#L33) · [`arrivals_at`](lean/Weights/Conclusions.lean#L54)

<a id="r7-3"></a>

### Corollary 7.3 · Eventual strict decrease

[`cor:loss`](paper/main.tex#L1727) · [Audit](lean/Audit/Main.lean#L876)

I, S and L. The bound on all arrivals uses I. Only the companion loss estimate `old_estimate` needs S and L. Their comparison gives eventual strict decrease of the uncorrected total score. `Decrease` has one pair of uniform constants for every later level and the limit. `Later` encodes both cases.

[`Histories.balance`](../optimal-histories/lean/Histories/Accounting.lean#L50) · [`balance_loss`](lean/Weights/Coding.lean#L44) · [`enhanced_eq`](lean/Weights/Loss.lean#L24) · [`old_estimate`](lean/Weights/Loss.lean#L27) · [`norm_control`](lean/Weights/Variation.lean#L55) · [`later_le`](lean/Weights/Variation.lean#L73) · [`future_relative`](lean/Weights/Loss.lean#L48) · [`eventually_falls`](lean/Weights/Loss.lean#L54) · [`total_decrease`](lean/Weights/Loss.lean#L68) · [`row_sum_full`](lean/Weights/Interfaces.lean#L190) · [`sum_norm_later`](lean/Weights/Interfaces.lean#L220)

<a id="r8-1"></a>

### Proposition 8.1 · Cylinder bound

[`prop:path`](paper/main.tex#L1814) · [Audit](lean/Audit/Main.lean#L901)

No inputs. A subsequence of the conditional probability measures on the compact space of bits converges weakly. Every cylinder inequality holds with the same constant.

[`run_mass`](lean/Weights/Duration.lean#L59) · [`run_clopen`](lean/Weights/Cylinders.lean#L27) · [`run_extend`](lean/Weights/Cylinders.lean#L61) · [`condition_apply`](lean/Weights/Cylinders.lean#L76) · [`cond_bound`](lean/Weights/PathMeasure.lean#L24) · [`clopen_limit`](lean/Weights/PathMeasure.lean#L56) · [`path_measure`](lean/Weights/PathMeasure.lean#L68) · [`two_measurable`](lean/Weights/Covers.lean#L19) · [`two_borel`](lean/Weights/Covers.lean#L20)

<a id="r8-2"></a>

### Lemma 8.2 · An upper exit

[`lem:ramp`](paper/main.tex#L1862) · [Audit](lean/Audit/Main.lean#L922)

No inputs. The stopped estimate is obtained by induction on a finite bit string, allowing a negative overshoot of at most one.

[`Crossing.small_exp`](lean/Weights/Exits.lean#L29) · [`Crossing.start`](lean/Weights/Exits.lean#L36) · [`Crossing.finish`](lean/Weights/Exits.lean#L44) · [`Crossing.centered`](lean/Weights/Exits.lean#L51) · [`Crossing.step`](lean/Weights/Exits.lean#L78) · [`Crossing.reach_cost`](lean/Weights/Reach.lean#L35) · [`Crossing.reach_prob`](lean/Weights/Reach.lean#L75) · [`exit_before_negative`](lean/Weights/Interfaces.lean#L224)

<a id="r8-3"></a>

### Proposition 8.3 · Growth under the limiting law

[`prop:growth`](paper/main.tex#L1894) · [Audit](lean/Audit/Main.lean#L941)

No inputs. Borel–Cantelli is used with uniform control of every bit time in each block. The final growth statement uses the actual durations on almost every path.

[`cost_bound`](lean/Weights/Timed.lean#L60) · [`PathLaw.temporal`](lean/Weights/Timed.lean#L74) · [`PathLaw.few_lows`](lean/Weights/Minima.lean#L55) · [`PathLaw.floor`](lean/Weights/Minima.lean#L76) · [`PathLaw.returns`](lean/Weights/Returns.lean#L29) · [`PathLaw.late_high`](lean/Weights/Returns.lean#L61) · [`PathLaw.peaks`](lean/Weights/Envelope.lean#L44) · [`PathLaw.envelope`](lean/Weights/Envelope.lean#L73) · [`growth`](lean/Weights/Dimension.lean#L39) · [`PathLaw.rises`](lean/Weights/Dimension.lean#L64)

<a id="r9-1"></a>

### Theorem 9.1 · Finer measures

[`thm:fine`](paper/main.tex#L1949) · [Audit](lean/Audit/Main.lean#L964)

I only for the small positive cubic-root correction on the entire tree. General gauges use `Measure.mkMetric`, with ordinary Hausdorff measure for pure powers. For all smaller-than-square-root powers on the rising set the null cover is independent of I. No exact gauge is claimed.

[`diameter_scale`](lean/Weights/Radii.lean#L77) · [`null_patches`](lean/Weights/Covers.lean#L50) · [`mass_lower`](lean/Weights/Mass.lean#L50) · [`PathLaw.thin`](lean/Weights/Density.lean#L24) · [`PathLaw.large`](lean/Weights/Density.lean#L70) · [`PathLaw.above`](lean/Weights/Density.lean#L75) · [`rising_dimension`](lean/Weights/Rising.lean#L114) · [`cheap_null`](lean/Weights/Rising.lean#L89) · [`nonnegative_null`](lean/Weights/Rising.lean#L100) · [`rising_small`](lean/Weights/Subroot.lean#L62) · [`confined_bound`](lean/Weights/Tube.lean#L89) · [`tube_payment`](lean/Weights/Gauge.lean#L62) · [`confined_null`](lean/Weights/Gauge.lean#L83) · [`spike_null`](lean/Weights/Spikes.lean#L53) · [`no_spikes_confined`](lean/Weights/Dichotomy.lean#L73) · [`tree_cover`](lean/Weights/Dichotomy.lean#L94) · [`small_gauge`](lean/Weights/Dichotomy.lean#L103) · [`gauge_zero`](lean/Weights/Interfaces.lean#L251) · [`PathLaw.both_large`](lean/Weights/Interfaces.lean#L246)

<a id="r9-2"></a>

### Proposition 9.2 · Gain thresholds

[`prop:gain`](paper/main.tex#L2075) · [Audit](lean/Audit/Main.lean#L1005)

The logarithmic threshold, the limsup criterion and the positive linear deviation use no inputs. Only `largeLoss_dimension` uses I. The latter concerns each fixed positive rate, without asserting a dimension drop uniform in that rate.

[`below_tilt`](lean/Weights/Rising.lean#L22) · [`weighted_null`](lean/Weights/Rising.lean#L58) · [`allowance_sum`](lean/Weights/Boundary.lean#L35) · [`gain_price`](lean/Weights/Boundary.lean#L55) · [`nearGain_null`](lean/Weights/Boundary.lean#L71) · [`nearGain_dimension_le`](lean/Weights/Boundary.lean#L82) · [`logarithmic_boundary`](lean/Weights/Boundary.lean#L112) · [`upperGain_eq`](lean/Weights/Boundary.lean#L126) · [`upperGain_dimension`](lean/Weights/Boundary.lean#L92) · [`linear_drop`](lean/Weights/Boundary.lean#L170) · [`largeGain_dimension`](lean/Weights/Boundary.lean#L197) · [`largeLoss_dimension`](lean/Weights/Boundary.lean#L205)

<a id="r9-3"></a>

### Proposition 9.3 · Nonnegative gain levels

[`prop:levels`](paper/main.tex#L2148) · [Audit](lean/Audit/Main.lean#L1032)

No inputs. The limit and limsup use the number of odd steps in the denominator. The upper cover uses bit length. The almost sure frequency limit is applied even at the random duration. The endpoints use the rising set and the all-ones path. The exact level has an advantage bound which may depend on $q$. Only the infinitely-often set at the top rate is asserted to be a singleton.

[`frequency_ae`](lean/Weights/Frequency.lean#L43) · [`log_wt`](lean/Weights/Frequency.lean#L78) · [`typical_mass`](lean/Weights/Frequency.lean#L87) · [`typical_gain`](lean/Weights/Frequency.lean#L99) · [`typical_decay`](lean/Weights/Frequency.lean#L112) · [`rate_mass`](lean/Weights/Frequency.lean#L125) · [`rate_level_lower`](lean/Weights/Frequency.lean#L161) · [`light_sum`](lean/Weights/Spectrum.lean#L26) · [`light_at`](lean/Weights/Spectrum.lean#L35) · [`upper_often`](lean/Weights/Spectrum.lean#L60) · [`rate_null`](lean/Weights/Spectrum.lean#L72) · [`rate_dim_upper`](lean/Weights/Spectrum.lean#L97) · [`positive_spectrum`](lean/Weights/Spectrum.lean#L126) · [`rising.sublinear`](lean/Weights/Spectrum.lean#L135) · [`spectrum_start`](lean/Weights/Spectrum.lean#L150) · [`rate_slope`](lean/Weights/Spectrum.lean#L162) · [`entropy_slope`](lean/Weights/Spectrum.lean#L165) · [`entropy_continuous`](lean/Weights/Spectrum.lean#L167) · [`maximal_dim`](lean/Weights/Spectrum.lean#L171) · [`Histories.ones_data`](../optimal-histories/lean/Histories/Ones.lean#L32) · [`Histories.ones_label`](../optimal-histories/lean/Histories/Ones.lean#L75) · [`Histories.ones_win`](../optimal-histories/lean/Histories/Ones.lean#L71) · [`Histories.ones_bias`](../optimal-histories/lean/Histories/Ones.lean#L53) · [`Histories.ones_eq`](../optimal-histories/lean/Histories/Ones.lean#L63) · [`Histories.table_bound`](../optimal-histories/lean/Histories/Ones.lean#L19) · [`ones_run_bits`](lean/Weights/Levels.lean#L23) · [`ones_run_margin`](lean/Weights/Levels.lean#L40) · [`all_true_hit`](lean/Weights/Levels.lean#L58) · [`maximal_gain`](lean/Weights/Levels.lean#L69) · [`level_law`](lean/Weights/Levels.lean#L81) · [`higher_level`](lean/Weights/Levels.lean#L117) · [`gain_law`](lean/Weights/Levels.lean#L124) · [`gain_empty`](lean/Weights/Levels.lean#L150) · [`address_ones`](lean/Weights/Extremes.lean#L42) · [`stamp_at_max`](lean/Weights/Extremes.lean#L58) · [`maximal_singleton`](lean/Weights/Extremes.lean#L65) · [`gain_nonempty_iff`](lean/Weights/Extremes.lean#L103)

<a id="r9-4"></a>

### Proposition 9.4 · Ordinary integer paths

[`prop:ordinary`](paper/main.tex#L2220) · [Audit](lean/Audit/Main.lean#L1109)

No inputs. `finiteGainSum` is the image of the retained paths with summable inverse gains. The series starts at zero. The identity for the partial sums and the expression for the infinite sum in terms of forward energy are explicit. `return_rate` uses any positive return. A component is determined by a meeting of orbits. `series_iff_tends` compares summability with actual escape on an ordinary winning path. The existence tests do not assert that either obstruction occurs, or that an integer must belong to the smaller rising subset.

[`X_zero`](lean/Weights/PathSeries.lean#L25) · [`rising_summable`](lean/Weights/PathSeries.lean#L34) · [`eventual_gain`](lean/Weights/PathSeries.lean#L42) · [`finiteGain_sub`](lean/Weights/PathSeries.lean#L47) · [`finiteGain_size`](lean/Weights/PathSeries.lean#L52) · [`integer_energy`](lean/Weights/PathSeries.lean#L63) · [`energy_exp`](lean/Weights/PathSeries.lean#L72) · [`gain_sum_identity`](lean/Weights/PathSeries.lean#L80) · [`integer_sum`](lean/Weights/PathSeries.lean#L92) · [`return_decrement`](lean/Weights/OrbitRates.lean#L20) · [`return_rate`](lean/Weights/OrbitRates.lean#L30) · [`cyclic_slope`](lean/Weights/OrbitRates.lean#L60) · [`near_zero_sub`](lean/Weights/OrbitRates.lean#L67) · [`upperGain_integer`](lean/Weights/OrbitRates.lean#L84) · [`near_zero_integer`](lean/Weights/OrbitRates.lean#L105) · [`finiteGain_integer`](lean/Weights/OrbitRates.lean#L97) · [`complement_integer`](lean/Weights/OrbitRates.lean#L110) · [`integer_floor`](lean/Weights/OrbitRates.lean#L115) · [`integer_other`](lean/Weights/OrbitRates.lean#L137) · [`one_rate`](lean/Weights/OrbitRates.lean#L147) · [`slowest_no_integer`](lean/Weights/OrbitRates.lean#L153) · [`periodic_meets_one`](lean/Weights/Components.lean#L20) · [`escape_test`](lean/Weights/Components.lean#L29) · [`other_cycle_test`](lean/Weights/Components.lean#L39) · [`Histories.energy_clock`](../optimal-histories/lean/Histories/Core.lean#L139) · [`Histories.cost_lt_infinity`](../optimal-histories/lean/Histories/First.lean#L41) · [`Histories.infinity_limit`](../optimal-histories/lean/Histories/First.lean#L37) · [`Histories.not_escape_iff`](../optimal-histories/lean/Histories/Orbits.lean#L63) · [`Histories.Escapes.leaves`](../optimal-histories/lean/Histories/Orbits.lean#L94) · [`Histories.has_permanent`](../optimal-histories/lean/Histories/Names.lean#L23) · [`Histories.permanent_hits_one`](../optimal-histories/lean/Histories/Fixed.lean#L58) · [`Histories.permanent_one`](../optimal-histories/lean/Histories/Fixed.lean#L56) · [`Histories.Cyclic.transfer`](../optimal-histories/lean/Histories/Orbits.lean#L75) · [`Histories.Escapes.transfer`](../optimal-histories/lean/Histories/Orbits.lean#L83) · [`escapes_tend`](lean/Weights/Components.lean#L56) · [`sum_gain_tends`](lean/Weights/Components.lean#L67) · [`tends_iff_escape`](lean/Weights/Components.lean#L74) · [`series_iff_tends`](lean/Weights/Components.lean#L82)

<a id="r10-1"></a>

### Proposition 10.1 · Exact durations and denominators

[`prop:duration`](paper/main.tex#L2298) · [Audit](lean/Audit/Main.lean#L1188)

No inputs. The kernel checks the small test of 131 entries. `Slow.Projected` is the bound on any competitor, including the two cases with dyadic terminal numerator. `Slow.longWord q r` is the repeated block with its initial gap and final string of twos. `Slow.sharp_word` gives the record and exact advantage on every realization. `Slow.long_label` gives a least representative. `Slow.scale_iff` gives the least sufficient binary scale for each depth, also covering depth zero. `Slow.scale_odd` is the exact integer-valued version for odd endpoints. `Slow.least_attaining` and `Slow.every_minimal` retain the first depth where the maximum is attained.

[`Slow.finite_guard`](lean/Weights/Basin.lean#L38) · [`Slow.loop_sound`](lean/Weights/Basin.lean#L40) · [`Slow.clear_sound`](lean/Weights/Basin.lean#L55) · [`Slow.guard_value`](lean/Weights/Basin.lean#L68) · [`Slow.first_entry`](lean/Weights/Basin.lean#L80) · [`Slow.period_nine`](lean/Weights/Basin.lean#L101) · [`Slow.antecedent`](lean/Weights/Basin.lean#L126) · [`Slow.lift_link`](lean/Weights/Lift431.lean#L20) · [`Slow.lift_record`](lean/Weights/Lift431.lean#L33) · [`Slow.whole_project`](lean/Weights/Projection.lean#L33) · [`Slow.dyadic_project`](lean/Weights/Projection.lean#L52) · [`Slow.half_project`](lean/Weights/Projection.lean#L76) · [`Slow.split_eighth`](lean/Weights/Projection.lean#L85) · [`Slow.eighth_project`](lean/Weights/Projection.lean#L92) · [`Slow.project_ready`](lean/Weights/Price431.lean#L84) · [`Slow.earlier_price`](lean/Weights/Price431.lean#L59) · [`Slow.attain_price`](lean/Weights/Lift431.lean#L106) · [`Slow.price_top`](lean/Weights/Price431.lean#L106) · [`Slow.price_previous`](lean/Weights/Price431.lean#L116) · [`Slow.extreme_bits`](lean/Weights/LongWord.lean#L48) · [`Slow.long_shape`](lean/Weights/LongWord.lean#L64) · [`Slow.alignedAt.next`](lean/Weights/LongWord.lean#L26) · [`Slow.ready_word`](lean/Weights/LongWord.lean#L117) · [`Slow.Ready.optimal`](lean/Weights/AllDepths.lean#L25) · [`Slow.long_label`](lean/Weights/AllDepths.lean#L51) · [`Slow.top_hit`](lean/Weights/AllDepths.lean#L75) · [`Slow.ready_exact`](lean/Weights/AllDepths.lean#L86) · [`Slow.long_time`](lean/Weights/AllDepths.lean#L47) · [`Slow.sharp_word`](lean/Weights/AllDepths.lean#L106) · [`Slow.maximal_time`](lean/Weights/AllDepths.lean#L111) · [`Slow.odd_value`](lean/Weights/AllDepths.lean#L131) · [`Slow.scale_iff`](lean/Weights/AllDepths.lean#L149) · [`Grid.table_nat_sharp`](lean/Weights/Exact.lean#L48) · [`Slow.cycle_iff`](lean/Weights/Basin.lean#L142) · [`Slow.least_attaining`](lean/Weights/Lift431.lean#L77) · [`Slow.every_minimal`](lean/Weights/Lift431.lean#L94) · [`Slow.every_competitor`](lean/Weights/OptimalCut.lean#L61) · [`Slow.scale_odd`](lean/Weights/AllDepths.lean#L169)

<a id="r10-2"></a>

### Proposition 10.2 · Near-maximal durations

[`prop:rigid`](paper/main.tex#L2469) · [Audit](lean/Audit/Main.lean#L1267)

No inputs. `Slow.maximal_repeated` is only about depths congruent to one modulo four. A nine-gap group reduces the next duration allowance by one quarter of a bit. Formal descriptions use finite sets of marked lists with a cutoff large enough for each depth, and uniform product bounds. The double sum is written as summability over depths of finite sums on the labels. The vanishing measure is a statement about infinitely many visits.

[`Clock.PhaseOne.back`](lean/Weights/Rigidity.lean#L21) · [`Clock.PhaseTwo.back`](lean/Weights/Rigidity.lean#L48) · [`Clock.PhaseThree.back`](lean/Weights/Rigidity.lean#L58) · [`Clock.PhaseThree.high`](lean/Weights/Rigidity.lean#L107) · [`Clock.PhaseOne.equality`](lean/Weights/Rigidity.lean#L133) · [`Clock.PhaseOne.restart`](lean/Weights/Rigidity.lean#L145) · [`Clock.PhaseOne.skip`](lean/Weights/Rigidity.lean#L158) · [`Clock.regular_word`](lean/Weights/Rigidity.lean#L170) · [`Clock.along`](lean/Weights/Rigidity.lean#L180) · [`Clock.unique_extreme`](lean/Weights/Rigidity.lean#L188) · [`Slow.only_one`](lean/Weights/AllDepths.lean#L120) · [`Slow.maximal_repeated`](lean/Weights/Slow.lean#L201) · [`Clock.PhaseOne.parse`](lean/Weights/Parsing.lean#L83) · [`Clock.parses`](lean/Weights/Parsing.lean#L118) · [`Clock.total_short`](lean/Weights/ParseWeight.lean#L63) · [`Clock.total_pieces`](lean/Weights/ParseWeight.lean#L79) · [`Clock.total_library`](lean/Weights/ParseWeight.lean#L88) · [`Clock.total_codes`](lean/Weights/ParseWeight.lean#L109) · [`Clock.total_labels`](lean/Weights/Slack.lean#L26) · [`Clock.total_summable`](lean/Weights/Slack.lean#L52) · [`Clock.charge_loss`](lean/Weights/SlowDimension.lean#L26) · [`Clock.loss_cover`](lean/Weights/SlowDimension.lean#L47) · [`Clock.near_minimum`](lean/Weights/SlowDimension.lean#L74) · [`Clock.slowest_sub`](lean/Weights/SlowDimension.lean#L91) · [`Clock.slowest_null`](lean/Weights/SlowDimension.lean#L105) · [`Clock.slowest_dimension`](lean/Weights/SlowDimension.lean#L110) · [`Slow.maximal_as_points`](lean/Weights/OptimalCut.lean#L89) · [`Slow.near_minimum_explicit`](lean/Weights/OptimalCut.lean#L101)
