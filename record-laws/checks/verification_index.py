"""Generate or check the article-to-Lean index and the two print audits.

The default is read-only. Regeneration after edits needs --write.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

from build import HERE, ROOT, project, read, require

AUDIT = HERE / "Audit"
PREFIX = "Collatz.Weights."
DECL = re.compile(r"^(?:@\[[^\]]+\]\s+)?(?:scoped\s+)?(namespace|end|def|lemma|theorem|abbrev|inductive|structure|instance) ([^ :\n]+)", re.M)
TEX = re.compile(r"\\section\{([^}]+)\}|\\begin\{(theorem|lemma|proposition|example|corollary)\}"
                 r"\[([^]]+)\]\\label\{([^}]+)\}")

# One key per result. The order and numbers are read from the actual TeX.
INDEX = {
    "thm:labels": (
        "occurs_pos arrival_fresh fresh_arrival peak_greatest seen_iff heavy_iff count_both count_upper count_lower many_heavy label_count entropy_summable new_band top_diverges series_threshold tail_upper tail_lower critical_tails",
        "I for the upper bounds, convergence at the endpoint and the two-sided tails. The lower counts and divergence below the endpoint need no external input. `peak_greatest` identifies the supremum over every depth. The conditions on the two filtered finite sets are proved for real cutoffs."),
    "thm:paths": (
        "address_dist address_parity parity_address patch_diameter integer_tree rising_integer path_measure PathLaw.rises rising_dimension entropy_null tree_dimension stamps_strict infinite_ones remains_zero PathLaw.countable_zero",
        "I for the upper bound and critical nullity of the full tree. The full-dimensional subset, its critical nullity, the isometry, the statements on integers and the lower bound for the tree are unconditional. The infinite path law uses actual cylinders in the space of bits."),
    "thm:partition": (
        "survive_Z identity critical_eq scale_rpow band_lower left_law critical_law right_law near_transition right_limit partition joint_near joint_laws gap_product survive_geometric",
        "I for the full range. `near_transition` gives the same estimates on and to the right of a left neighbourhood of the transition without I. The positive limit uses no input. `Law` contains the lower estimate with a fixed advantage and the two sums over arrivals."),
    "thm:survival": (
        "cyl_mass hit_iff hit_unique run_mono run_mass survive_tends negative_survival center_lower center_upper positive_survival central_survival full_gap_cylinder run_div_bias",
        "No inputs. `survive` is the probability for geometric gaps. The product-space events have an extra initial factor of $q$. Positive survival above the transition is a statement about one infinite intersection."),
    "thm:slow": (
        "Clock.sharp_duration Slow.four_gaps Slow.blocks Slow.align Slow.block_record Slow.point_eq Slow.point_bits Slow.point_boundary Slow.point_survives Slow.advantage_exact Slow.point_pattern Slow.minimal_neg Slow.all_times Slow.rate_floor Slow.point_rate Slow.minimal_level Slow.least_rate Slow.min_rate Slow.loss_range Slow.point_not_nat Clock.near_minimum Clock.slowest_null Clock.slowest_dimension Clock.min_dimension Slow.exact_actual Slow.slowest_nonempty",
        "No inputs. The fraction is an actual 2-adic integer and has no natural-number representative. Its gaps start with $2$ and then repeat the block $(2,1,2,4)$. `Slow.advantage_exact` tests every real cutoff at each depth from five onwards. Even the set where the lower limit is minimal has Hausdorff dimension zero. See the two propositions in Section 10."),
    "lem:finite": (
        "Histories.offset_sum Histories.bias_word Histories.word_record Histories.code_iff Histories.periods Histories.maxima Histories.row_unique Histories.margin_bounds Histories.margin_anti Histories.duration_bound Histories.displayed_iff retained_iff margin_eq selected_zero duration_slice word_margin same_word winning_representative unique_record_class parent_same same_row_word Histories.word_endpoint Histories.Win.prefix",
        "No inputs. Use the earlier coding, table and inheritance results on actual starts. `duration_slice` identifies the starts at a fixed duration and threshold with the earlier record filter."),
    "lem:children": (
        "Histories.child_unique Histories.earlier_child Histories.paired_child Histories.lift_mod Histories.sparse_card lifting siblings earlier_margin neighbour child_nonneg child_order childValue_eq child_pairs realized_child_value split_child",
        "No inputs. The bounds for missing children use zero advantage. The sparse bound is expressed as a bound on the number of positive lifts below a dyadic cutoff. `neighbour` locates a fresh child when the old label is used."),
    "prop:compare": (
        "new_lower chosen_charge group_compare fresh_price children_sum admitted_lower admitted_upper inverse_upper",
        "No inputs. The formal depth is $n+1$ with $n>0$. This restriction excludes the first layer, where the inverse-power upper bound can fail."),
    "lem:clock": (
        "Clock.end_two Clock.two_floor Clock.four_floor Clock.short_step Clock.long_step Clock.initial Clock.PhaseOne.next Clock.PhaseTwo.next Clock.PhaseThree.next Clock.PhaseFour.next Clock.PhaseOne.round Clock.PhaseOne.span Clock.uniform Clock.sharp_duration Clock.through_thirteen Histories.Win.prefix Slow.maximal_time Slow.all_prefix",
        "No inputs. The invariant uses the scaled numerator and both refinements at every prefix. The duration bound is attained after integer rounding at every positive depth."),
    "prop:continuation": (
        "low_bound bottom_bound stay_critical minimum_split continuation survive_bits center_upper",
        "No inputs. The estimate applies to initial intercepts including zero and all lengths. The starting time is excluded from the weak intercept test."),
    "prop:negative": (
        "mg_small descending Down.contract Down.killed negative_survival Down.exp_live",
        "No inputs. A finite-block contraction is iterated under any strict negative drift. At zero input it gives exponential decay already for the event with the weak intercept test."),
    "prop:near": (
        "B2.Band.critical_lower band_exists band_lower near_transition mild_tilt",
        "No inputs. The left neighbourhood is obtained from the weak barrier with a variable exponent. The partial law is then combined with the two laws at and above the transition."),
    "cor:subunit": (
        "labels_card price_split split_duration left_exponential by_length duration_exponential p_lower critical_upper elementaryBound_lt elementary_laws inverse_of_Z null_of_Z dimension_elementary fair_exp weighted_fair exponential_range subunit dimension_strict",
        "No inputs. A split by duration works uniformly for every power at or above the same exponent strictly between $\\theta$ and $s_c/(1+p)$. The rational comparison with $29/30$ is also formalized. The earlier fair-bit bound is included for comparison."),
    "lem:rival": (
        "B2.Band.rival_length B2.Band.rival_image B2.Band.shifts_card B2.Band.rival_mass Up.im_cost Up.rival_bound Up.threats_bound B2.num_injective B2.Band.shift_length B2.Band.shift_range B2.Band.shift_ratio B2.Band.shift_floor B2.Band.shift_displacement",
        "No inputs. A competing string can start at any nonnegative integer, as in [the definition of a rival](../critical-records/lean/Records/BandTransport.lean#L25). The companion comparison bounds the integer shift and recovers the suffix. The shifted probabilities are estimated at the central bias and above it separately."),
    "lem:charge": (
        "B2.Band.jump_at_end Change.weight Change.represented_cost many_hits charge fee_sum bill_le charged_lower center_pay center_lower Up.enough_bill Up.paid B2.Band.clean_code",
        "No inputs. The duration is held fixed while summing over counts. The shift `extra L` is $4L$. The finite truncation gives one positive margin for all sufficiently large depths."),
    "lem:real": (
        "table_double step_residue route_bits odd_table bit_table realized realized_start later Slow.boundary_fails Slow.last_failure",
        "No inputs. `realized_start` handles the actual iterates. The transfer only needs the existence of a starting residue for the finite bit string. `Slow.last_failure` gives a record of fourteen gaps for which the test fails at time 29. The uniform starting time 30 is therefore optimal. The endpoint is included."),
    "lem:barrier": (
        "Grid.width Grid.p_upper Grid.ceilRoot_iff Grid.pre_witness Grid.Checked.valid Grid.build_data Grid.lower_bound Grid.U_rec Grid.grid_cost Grid.band_bound Grid.high_bound Grid.high_cost Grid.one_step Grid.barrier barrier_exists Grid.decode_encode Grid.keep_iff Grid.allowable_iff Grid.direct_iff Grid.direct_equivalence Grid.pre_limit Grid.multiplier_bounds Grid.arithmetic_limits Grid.cutoff_limits Grid.rounded_iff Grid.entryTest_iff Grid.atWord_eq Grid.packet_correct Grid.table_nat Grid.floorTable_exact Grid.pre_exact Grid.replay_exact Grid.reverse_iff Grid.reverse_eq Grid.reverse_keep Grid.reverse_edge Grid.reverse_unit Grid.table_double_eq Grid.threshold_mono Grid.threshold_pair Grid.active_pair Grid.active_left Grid.active_up Grid.outlay_zero Grid.keep_38 Grid.short_iff Grid.shorten_valid Grid.serial_bounds Grid.serial_injective Grid.serial_onto Grid.code22_lt Grid.parse22_code22 Grid.packed_iff Grid.packed_suffices Grid.mesh_succ Grid.big_step Grid.hits_two Grid.hits_close Grid.above_edge Grid.hits_empty_above Grid.bound_hits Grid.table_nat_sharp Grid.floorTable_exact_sharp Grid.depth_thirteen Grid.keep_29 Clock.backward_ok Clock.example_orbit Clock.cut_sound Clock.cut13 Clock.cut12 Clock.example_win Clock.example_label Clock.example_height Clock.scale_minimal Grid.last_column_value Grid.table_second Grid.active_last_iff Grid.field_window Grid.code22_parse22 Grid.encode_decode Slow.example_word Grid.omitted_column Grid.cut23 Grid.value23 Grid.equality_boundary Grid.equality_boundary29 Grid.split_quotient Grid.splitCap_iff Grid.split_allowable Grid.split_limits Grid.floor29_bound Grid.floor29_limits Grid.active29 Grid.split_check Grid.read_span Grid.fill_octets Grid.read_buffer Grid.read_field Grid.padding Grid.streamed_eq Grid.streamed_check Grid.position_bound Grid.reported_layout",
        "I. The tests are finite natural-number comparisons. The passage to rational bounds, exact grid membership, extension to unbounded heights and construction of the real potential are all proved. `Grid.Valid` is an intermediate structure constructed from I. A separate equivalence connects the flat byte stream and the row comparisons. Bounds for the main integer sums hold for every table of the specified type. [packet.py](checks/packet.py) generates additional kernel proofs of all 23,177 header entries. The minimal exact binary scale $2^{29}$ at depth 13, integer rounding at any sufficient scale, the inverse residue enumeration and the strict cutoff comparison are proved without I. The two-cell rule, the paired cutoff, uniqueness of the empty column, rounding with slack and both directions of the byte and 22-bit encoding are separate theorems. `Grid.packed_suffices` concludes I from passing the shorter integer check. At $u=61$ the test is exactly at equality in row 256 for $a=3,4$. Both pass in row 257. `Grid.equality_boundary` checks the two sides of this cutoff. `Grid.split_check` justifies the independent quotient-and-remainder test. `Grid.streamed_check` matches the sequential 22-bit reader with the mathematical inequalities. `Grid.reported_layout` converts the reported field count to bytes and padding without proving the count itself. The raw counts, minima and hashes of particular computations are external."),
    "lem:contract": (
        "Barrier.stopped_sum stopped_flow_sum kernelCost_pos stopped_flow_le Barrier.stopped_boost Barrier.bound_sum Barrier.toKernel Kernel.renewal renewal_exists crossing_kernel",
        "I for existence. Abstract results first take a barrier and then a kernel. `crossing_kernel` combines the infinite-series bound, summability and the pointwise bound. The polynomial bound on individual terms is used for the shifted convolution."),
    "prop:endpoint": (
        "Renewal.tilted Tilted.survival Tilted.endpoint transfer Tilted.uniform sharp_endpoint terminal_laws plunged_as_completed",
        "I. The exponent for the minimum is chosen before the terminal tilt. For the original strings the first 30 bits are separated and all possible residues are summed over. No independence of the starting residue from the suffix is assumed."),
    "thm:moment": (
        "dip_iff draw_both plunged_price slices joint moment_joint row_sum critical_moment all_moments all_moments_explicit",
        "I. The minimum includes time zero. `draw` includes the factor $\\log 3$. `critical_moment` treats every $n\\ge30$. `all_moments` covers the remaining initial depths. The same positive exponent works for all the indicated terminal tilts. `all_moments_explicit` gives the power of two and both logarithmic factors in the paper's normalization."),
    "prop:scalar": (
        "Scalar.profile Scalar.covered Scalar.tent Scalar.point Scalar.tent_zero Scalar.tent_top Scalar.tent_mid Scalar.tent_bounds Scalar.margin Scalar.margin_eq Scalar.tent_cost Scalar.price_floor Scalar.numerator Scalar.precedes Scalar.dyadic Scalar.small Scalar.middle Scalar.up_small Scalar.up_middle Scalar.sites Scalar.residue_needed",
        "No inputs. The admissible states need not all be reachable. Any barrier with the stated saving has two different values at a common height on the four indicated residues. The comparison of the piecewise linear function holds on the entire interval. Its exact minimal slack is attained at 384. The height test for the four dyadic residues is proved by induction for all depths. The assertion makes no claim that this particular grid or size of witness is necessary."),
    "cor:variation": (
        "Histories.stable_mass total_variation mass_convergence power_variation set_variation support_eventual support_convergence diverging_mass unrestricted_variation sum_abs_mass sum_change elementary_laws",
        "I for the summability and convergence assertions at and above the endpoint. Pointwise stabilization and divergence below it are unconditional. The limiting support is tested on actual natural numbers embedded in the 2-adics. The weaker range starting at an exponent strictly below $s_c/(1+p)$ is unconditional, with the same power in the two support estimates."),
    "prop:jumps": (
        "Histories.board_tsum jump_factor marked_bounds Law.jumps cancellation order_one mean_eq birth_eq all_births band_ratio Law.jump_law arrivals_at",
        "I for the full range of orders. The factorization, the jump estimate given a law and the band identity are unconditional. The one-step formula is over the complete ternary period. The factor of two uses a coefficient weighted among all starts."),
    "cor:loss": (
        "Histories.balance balance_loss enhanced_eq old_estimate norm_control later_le future_relative eventually_falls total_decrease row_sum_full sum_norm_later",
        "I, S and L. The bound on all arrivals uses I. Only the companion loss estimate `old_estimate` needs S and L. Their comparison gives eventual strict decrease of the uncorrected total score. `Decrease` has one pair of uniform constants for every later level and the limit. `Later` encodes both cases."),
    "prop:path": (
        "run_mass run_clopen run_extend condition_apply cond_bound clopen_limit path_measure two_measurable two_borel",
        "No inputs. A subsequence of the conditional probability measures on the compact space of bits converges weakly. Every cylinder inequality holds with the same constant."),
    "lem:ramp": (
        "Crossing.small_exp Crossing.start Crossing.finish Crossing.centered Crossing.step Crossing.reach_cost Crossing.reach_prob exit_before_negative",
        "No inputs. The stopped estimate is obtained by induction on a finite bit string, allowing a negative overshoot of at most one."),
    "prop:growth": (
        "cost_bound PathLaw.temporal PathLaw.few_lows PathLaw.floor PathLaw.returns PathLaw.late_high PathLaw.peaks PathLaw.envelope growth PathLaw.rises",
        "No inputs. Borel–Cantelli is used with uniform control of every bit time in each block. The final growth statement uses the actual durations on almost every path."),
    "thm:fine": (
        "diameter_scale null_patches mass_lower PathLaw.thin PathLaw.large PathLaw.above rising_dimension cheap_null nonnegative_null rising_small confined_bound tube_payment confined_null spike_null no_spikes_confined tree_cover small_gauge gauge_zero PathLaw.both_large",
        "I only for the small positive cubic-root correction on the entire tree. General gauges use `Measure.mkMetric`, with ordinary Hausdorff measure for pure powers. For all smaller-than-square-root powers on the rising set the null cover is independent of I. No exact gauge is claimed."),
    "prop:gain": (
        "below_tilt weighted_null allowance_sum gain_price nearGain_null nearGain_dimension_le logarithmic_boundary upperGain_eq upperGain_dimension linear_drop largeGain_dimension largeLoss_dimension",
        "The logarithmic threshold, the limsup criterion and the positive linear deviation use no inputs. Only `largeLoss_dimension` uses I. The latter concerns each fixed positive rate, without asserting a dimension drop uniform in that rate."),
    "prop:levels": (
        "frequency_ae log_wt typical_mass typical_gain typical_decay rate_mass rate_level_lower light_sum light_at upper_often rate_null rate_dim_upper positive_spectrum rising.sublinear spectrum_start rate_slope entropy_slope entropy_continuous maximal_dim Histories.ones_data Histories.ones_label Histories.ones_win Histories.ones_bias Histories.ones_eq Histories.table_bound ones_run_bits ones_run_margin all_true_hit maximal_gain level_law higher_level gain_law gain_empty address_ones stamp_at_max maximal_singleton gain_nonempty_iff",
        "No inputs. The limit and limsup use the number of odd steps in the denominator. The upper cover uses bit length. The almost sure frequency limit is applied even at the random duration. The endpoints use the rising set and the all-ones path. The exact level has an advantage bound which may depend on $q$. Only the infinitely-often set at the top rate is asserted to be a singleton."),
    "prop:ordinary": (
        "X_zero rising_summable eventual_gain finiteGain_sub finiteGain_size integer_energy energy_exp gain_sum_identity integer_sum return_decrement return_rate cyclic_slope near_zero_sub upperGain_integer near_zero_integer finiteGain_integer complement_integer integer_floor integer_other one_rate slowest_no_integer periodic_meets_one escape_test other_cycle_test Histories.energy_clock Histories.cost_lt_infinity Histories.infinity_limit Histories.not_escape_iff Histories.Escapes.leaves Histories.has_permanent Histories.permanent_hits_one Histories.permanent_one Histories.Cyclic.transfer Histories.Escapes.transfer escapes_tend sum_gain_tends tends_iff_escape series_iff_tends",
        "No inputs. `finiteGainSum` is the image of the retained paths with summable inverse gains. The series starts at zero. The identity for the partial sums and the expression for the infinite sum in terms of forward energy are explicit. `return_rate` uses any positive return. A component is determined by a meeting of orbits. `series_iff_tends` compares summability with actual escape on an ordinary winning path. The existence tests do not assert that either obstruction occurs, or that an integer must belong to the smaller rising subset."),
    "prop:duration": (
        "Slow.finite_guard Slow.loop_sound Slow.clear_sound Slow.guard_value Slow.first_entry Slow.period_nine Slow.antecedent Slow.lift_link Slow.lift_record Slow.whole_project Slow.dyadic_project Slow.half_project Slow.split_eighth Slow.eighth_project Slow.project_ready Slow.earlier_price Slow.attain_price Slow.price_top Slow.price_previous Slow.extreme_bits Slow.long_shape Slow.alignedAt.next Slow.ready_word Slow.Ready.optimal Slow.long_label Slow.top_hit Slow.ready_exact Slow.long_time Slow.sharp_word Slow.maximal_time Slow.odd_value Slow.scale_iff Grid.table_nat_sharp Slow.cycle_iff Slow.least_attaining Slow.every_minimal Slow.every_competitor Slow.scale_odd",
        "No inputs. The kernel checks the small test of 131 entries. `Slow.Projected` is the bound on any competitor, including the two cases with dyadic terminal numerator. `Slow.longWord q r` is the repeated block with its initial gap and final string of twos. `Slow.sharp_word` gives the record and exact advantage on every realization. `Slow.long_label` gives a least representative. `Slow.scale_iff` gives the least sufficient binary scale for each depth, also covering depth zero. `Slow.scale_odd` is the exact integer-valued version for odd endpoints. `Slow.least_attaining` and `Slow.every_minimal` retain the first depth where the maximum is attained."),
    "prop:rigid": (
        "Clock.PhaseOne.back Clock.PhaseTwo.back Clock.PhaseThree.back Clock.PhaseThree.high Clock.PhaseOne.equality Clock.PhaseOne.restart Clock.PhaseOne.skip Clock.regular_word Clock.along Clock.unique_extreme Slow.only_one Slow.maximal_repeated Clock.PhaseOne.parse Clock.parses Clock.total_short Clock.total_pieces Clock.total_library Clock.total_codes Clock.total_labels Clock.total_summable Clock.charge_loss Clock.loss_cover Clock.near_minimum Clock.slowest_sub Clock.slowest_null Clock.slowest_dimension Slow.maximal_as_points Slow.near_minimum_explicit",
        "No inputs. `Slow.maximal_repeated` is only about depths congruent to one modulo four. A nine-gap group reduces the next duration allowance by one quarter of a bit. Formal descriptions use finite sets of marked lists with a cutoff large enough for each depth, and uniform product bounds. The double sum is written as summability over depths of finite sums on the labels. The vanishing measure is a statement about infinitely many visits."),
}

DEFINITIONS = """
P p critical price distance scaleAt orderAt selected Z admitted inverse liftFactor Law model
logGain draw dip moment occurs arrival peak seen heavy countScale topLabel invLabel seriesTail
jumpMoment jumpScale marked bandJump future Later enhanced Decrease disagreement takeBits coin
coins cyl watch hit run remains survive normAt good fee bill depth modulus half child route
pass test Grid.mesh Grid.cutoff Grid.den Grid.val Grid.pu Grid.gu Grid.rhoN Grid.mod12
Grid.nUnits Grid.readV Grid.pre Grid.ceilRoot Grid.target Grid.wall Grid.divAt
Grid.coefficient Grid.tailWeight Grid.tip Grid.boundAt Grid.outlay Grid.bandSum
Grid.Certificate Grid.pack Grid.U Grid.cost stopped event factor plunged address paths tree
stamp X rising risingSet nonnegativeOften segment floorAt capAt lowerAt Crossing.ramp
Crossing.reach bigB bitLog fluct fine little smaller width spike confined JumpLaw Barrier
Kernel Renewal PathLaw normDiff Grid.byteCount Grid.residue Grid.slot Grid.byte Grid.word
Grid.keep Grid.allowable Grid.Direct Grid.wireBound Grid.wireSum weightedChange Grid.Checked
Grid.packetEntry Grid.packetTest allowance nearGain upperGain gainCost largeGain largeLoss
childValue Grid.floorTable Grid.halve Grid.triple Grid.reverseTable elementaryBound rate
binaryEntropy rateLevel rateUpper frequency light Grid.threshold Grid.active Grid.ShortTable
Grid.expand Grid.shorten Grid.ShortCheck Grid.startRow Grid.colBase Grid.Site Grid.serial
Grid.Field Grid.extractField Grid.joinFields Grid.digitList Grid.code22 Grid.parse22
Grid.increment Grid.hits Clock.limit Clock.spill Clock.cut Clock.upTo Clock.backward Slow.step
Slow.leads Slow.loop Slow.clear Slow.test Slow.minimalRate Slow.slowGain Slow.point
Clock.PhaseOne Clock.PhaseTwo Clock.PhaseThree Clock.PhaseFour Slow.Projected Slow.root
Slow.shiftBy Slow.waitFor Slow.topValue Slow.alignedAt Slow.Ready Slow.toll Clock.extreme
Slow.longWord Clock.regular Clock.Mark Clock.concat Clock.join Clock.letters Clock.short
Clock.pieces Clock.library Clock.codes Clock.fee Clock.total Clock.series Clock.ratio
Clock.budget Clock.slack Clock.cost Clock.slowest finiteGainSum Grid.splitCap Grid.octets
Grid.residual Grid.toFetch Grid.carryAt Grid.freshAt Grid.bufferAt Grid.streamed
Scalar.profile Scalar.tent Scalar.numerator Scalar.sites
""".split()

INTRO = r"""# Verification index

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
"""


def qualify(key):
    return "Collatz." + key if key.startswith(("B2.", "Histories.")) else PREFIX + key


def declarations():
    """Locate every named article declaration and the companion lemmas in the index."""
    out = {}
    other = {k for refs, _ in INDEX.values() for k in refs.split()
             if k.startswith(("B2.", "Histories."))}
    for module, path in project(False).items():
        if module.startswith("Collatz."):
            continue
        source = read(path)
        ns = []
        for m in DECL.finditer(source):
            if m[1] == "namespace":
                ns.append(m[2])
                continue
            if m[1] == "end":
                if ns:
                    ns.pop()
                continue
            name = ".".join([*ns, m[2]])
            if module.startswith("Weights."):
                require(name.startswith(PREFIX), f"Review namespace of {name} in {path}")
                key = name.removeprefix(PREFIX)
                link = path.relative_to(ROOT).as_posix()
            else:
                key = name.removeprefix("Collatz.")
                if key not in other:
                    continue
                link = "../" + path.relative_to(ROOT.parent).as_posix()
            require(key not in out, f"Duplicate name {key}")
            out[key] = (link, 1 + source.count("\n", 0, m.start()), m[1])
    require(not other - out.keys(), f"Missing companion results {other - out.keys()}")
    require({"two_measurable", "two_borel"} <= out.keys(), "Missing scoped instances")
    return out


def paper():
    source = read(ROOT / "paper" / "main.tex")
    section = pos = 0
    items = []
    for m in TEX.finditer(source):
        if m[1]:
            section += 1
            pos = 0
            continue
        pos += 1
        end = source.index(r"\end{" + m[2] + "}", m.end())
        digest = sha256(" ".join(source[m.start():end].split()).encode("utf-8")).hexdigest()
        items.append((f"{section}.{pos}", m[2].title(), m[3], m[4],
                      1 + source.count("\n", 0, m.start()), digest))
    count = len(re.findall(r"\\begin\{(?:theorem|lemma|proposition|example|corollary)\}", source))
    require(count == len(items) == 33 and [it[3] for it in items] == list(INDEX),
            "Change in TeX theorem order, count, heading or label")
    return items


def audit_header(title):
    return ["module", "", "import Weights", "", f"/-! {title}",
            "Generated by checks/verification_index.py. -/", ""]


def checks(lines, key, definitions=False):
    name = qualify(key)
    lines.extend([f"#check {name}", f"#print axioms {name}"])
    if definitions:
        lines.append(f"#print {name}")


def generate():
    sources = declarations()
    items = paper()
    main = audit_header("Numbered statements, with hypotheses and axiom reports.")
    whole = sha256(read(ROOT / "paper" / "main.tex").encode("utf-8")).hexdigest()
    main.append(f"-- Complete TeX SHA256 after LF normalization: {whole}")
    defs = audit_header("Definitions behind the statements.")
    md = [INTRO.rstrip()]
    for key in DEFINITIONS:
        require(sources[key][2] in {"def", "structure", "abbrev"}, f"Definition expected at {key}")
        checks(defs, key, True)
    for num, kind, title, label, line, digest in items:
        keys, note = INDEX[label]
        heading = f"{kind} {num} · {title}"
        md.extend(["", f'<a id="r{num.replace(".", "-")}"></a>', "", f"### {heading}", "",
                   f"[`{label}`](paper/main.tex#L{line}) · [Audit](lean/Audit/Main.lean#L{len(main)+1})",
                   "", note, ""])
        main.append(f"-- {num} {label} | {title}")
        main.append(f"-- Statement SHA256 after normalizing spaces: {digest}")
        links = []
        for key in keys.split():
            path, lineno, _ = sources[key]
            links.append(f"[`{key}`]({path}#L{lineno})")
            checks(main, key)
        md.append(" · ".join(links))
        main.append("")
    return {ROOT / "verification.md": "\n".join(md) + "\n",
            AUDIT / "Main.lean": "\n".join(main),
            AUDIT / "Definitions.lean": "\n".join(defs) + "\n"}


def check_index(write=False):
    for path, content in generate().items():
        if write:
            path.write_text(content, encoding="utf-8", newline="\n")
        require(path.is_file() and read(path) == content,
                f"Review the mapping, then run verification_index.py --write for {path.name}")
    return len(INDEX)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace generated index and two audits")
    args = parser.parse_args()
    print(f"{check_index(args.write)} numbered statements. Source links and audit commands agree.")
