"""Match the numbered TeX statements with Lean declarations and generate the index."""
from __future__ import annotations

import argparse
import re
from project import AUDIT, LEAN, MORRIS, REPORT, ROOT, TEX, digest, inventory, read, require, store, table

# Each entry gives a fallback heading, proof links and a description of how
# to specialize the declarations to the statement. All names begin in Energy.
ITEMS = {
    "thm:energy": ("Energy and increments", """
        Adic.iid_gaps Adic.offset_hasSum Adic.offset_mod Adic.first_law Adic.offset_law
        syracZ_eq prob_syracZ oscill_masses verified_mixing
        Adic.offset_density Results.density_law Adic.integral_read
        increment_diff increment_pos Results.slope_formula Results.scalar_expansion
        positive_overlap full_parseval primitive_parseval Results.primitive_expansion
        Height.constant_limit Adic.fixed_eq Adic.clipped_limit Adic.haar_tail Adic.hard_limit
        Results.critical_law
        """, r"""`Adic.offset_density` identifies the Borel law of the infinite series. The cylinder integral and the convergence of the rows are in `density_law`. `increment_diff` and `primitive_parseval` use depth $n+1$ for the new information. `intercept` includes the initial energy 1. The formula relating `slope` and `kappa` is algebraic by definition. The substantive identification with the strict Haar tail and both finite parts is in `critical_law`."""),
    "thm:local": ("Local energy", """
        wave_step wave_error cost_rapid walk_project Results.square_transport
        projected_wave observed_sum local_bound local_summable local_constant_zero
        local_constant_mean Results.local_expansion
        """, r"""`wave n` is the square of the signed difference. The first error majorant is the absolute tail of `defectCost`. The second adds the scalar error at the initial depth. `local_bound` bounds the norm of each summand by `projectionError` independently of the observed depth. `observed m d` has full depth $d+m$."""),
    "thm:tv": ("Projected collision law", """
        Adic.agree_mass Adic.positive_agreement Adic.conditional_law Adic.conditional_projection
        Adic.list_square Adic.tilted_law Adic.identical_mass Adic.conditional_list
        Adic.identical_projection Adic.comparison Small.first_rows Small.second_rows Small.one_digit Small.comparison
        overlap_step overlap_converges Results.overlap_control
        Overlap.rate_formula Overlap.fractional_bound Overlap.weight_mean Overlap.total_loss
        Results.overlap_rates Results.variation_expansion Results.variation_overlap
        short_row perturb_centered Results.projection_expansion Results.projection_law
        Results.logarithmic_deficit Results.deficit_rates Overlap.parameter Results.projection_limits
        """, r"""`Adic.comparison` uses the same full depth for both events. `Small.comparison` checks the two examples preceding the theorem. `Small.one_digit` proves Avitia's one-digit identity directly from the square transfer. `overlapLimit` is the supremum in $m$ at a fixed multiplier. `projection_expansion` covers both formulas uniformly in $d=n-m$. In `overlap_rates` and `deficit_rates` the letter `L` denotes $U$ of the paper. `parameter` proves the rational choice of $s$ and $R$. `projection_limits` applies to every convergent subsequence. The other variation estimates give the fixed-resolution formula and coarser bounds."""),
    "thm:edge": ("Upper endpoint and Kolmogorov distance", """
        Height.excess_eq Height.above_eq Edge.strip_compare Edge.wash_out Edge.remainder_left
        Edge.remainder_right Edge.excess_profile Edge.moving_tail Edge.strict_profile
        Edge.Vanishes.tendsto Results.edge_laws Edge.peak_value Adic.conditional_cdf
        Height.log_cdf_sum Height.uniform_cdf_sum Height.log_distance_eq Results.kolmogorov_law
        """, r"""`Edge.Vanishes` quantifies over all sufficiently large $n$ and every real $x$ beyond one common threshold. The strict tail is added back to the excess, with a plus sign. `Edge.edgeConstant` is $\mathcal D_0-\Gamma+\kappa$. `Adic.conditional_cdf` identifies the distribution under the actual conditioning event. The second limit subtracts the first term before multiplying by $n$."""),
    "thm:increments": ("Gaussian law for the increments", """
        Adic.square_total Adic.wave_statistic Adic.tilt_statistic Adic.wave_cut Adic.tilt_cut
        Increment.weight_error Increment.tail_limit Increment.centered_lip Increment.centered_step
        Increment.deviations Increment.stabilized Increment.shift_limit Increment.upper_step
        Increment.poly_scale Increment.smooth_step Increment.stage_bound Increment.stage_residual
        Increment.smoothing Increment.smooth_expansion
        Increment.Grid.lead_eq Increment.Grid.floor_le Increment.Grid.peak_control
        Increment.Grid.diagonal Increment.Grid.peak_stabilizes Increment.Grid.peak_limit
        Increment.Grid.peak_bounds Increment.Grid.resize Increment.Grid.translate_size
        Increment.Grid.cell_expansion Increment.Grid.second_integral Increment.Grid.second_expansion
        Increment.Grid.response_bound Increment.Grid.spend_spread Increment.Grid.precise
        Increment.Grid.match_mean Increment.Grid.eliminate_gap Increment.Grid.bound_lower
        Increment.Grid.bound_upper Increment.Grid.precise_distance Increment.Grid.sixth_root
        Increment.Grid.sharp_rate Results.increment_center Results.increment_smoothing
        Results.lattice_constant Results.increment_gaussian
        """, r"""`Adic.square_total` gives the mass before projection. The integral identities include the strict cut and any real test in centered coordinates. `Increment.Family` includes every extra depth and the tilted limit. `increment_center` gives a uniform rapid majorant and rapid convergence in the second index. `increment_smoothing` is uniform in the translation and both depths. `lattice_constant` proves absolute convergence of the changes in the finite coefficients, the two rapid estimates and the positive bound. `precise` retains the distance from the signed extremum until the supremum is taken. `increment_gaussian` gives the unsmoothed Kolmogorov distance with one error bound $C/m$ for both families."""),
    "cor:coefficient": ("The two sides of the Gaussian approximation", """
        Increment.Grid.sidePeak_bounds Increment.Grid.side_extremum Increment.Grid.side_comparison
        Increment.Grid.side_stabilizes Increment.Grid.side_limit Increment.Grid.converge_side
        Increment.Grid.peak_max Increment.Grid.limit_max Increment.Grid.distance_max
        Increment.Grid.directed_rate Results.increment_sides
        Increment.Grid.positive_cells Increment.Grid.fromLeft_le Increment.Grid.fromRight_ge
        Increment.Grid.bracket_by_cells
        Increment.Grid.finite_extrema Increment.Grid.crest_upper
        Increment.Grid.positive_coefficient Increment.Grid.negative_coefficient
        Increment.Grid.evaluate_peak Increment.Grid.finite_evaluation Results.increment_coefficients
        Increment.Grid.pair_bound Increment.Grid.mean_top Increment.Grid.mean_bottom
        Increment.Grid.plus_limit_bound Increment.Grid.minus_limit_bound Increment.Grid.positive_limit
        Increment.Grid.tilted_point Increment.Grid.tilt_mono Increment.Grid.tilt_base
        Increment.Grid.tilt_shift Increment.Grid.shift_eventual Increment.Grid.tilt_peak
        Increment.Grid.positive_uniform Results.increment_sign Results.tilted_shift
        Results.increment_direction
        """, r"""`directed` takes the positive part after multiplying the strict upper tail minus the Gaussian tail by $s=\pm1$. The same convention is used for `sidePeak`. Both finite extrema are attained at cells of positive mass, even when all residues are admitted as evaluation points. `fromLeft` includes a whole step for equal phases. `fromRight` uses the actual value at the cut. `increment_coefficients` gives these two witnesses and the formulas for both signs. `tilted_shift` proves monotonicity of the centered tilted mean and a strict lower bound for its limit. In `increment_direction` the eventual depth is independent of the extra depth subject to the common lower bound on the mean shift."""),
    "lem:squares": ("Squares", """
        step_series tilt_series quadratic_step density_step diagonal_series off_ordered
        off_eq off_mean increment_pair
        """, r"""For a signed input use `quadratic_step` and uniqueness of the doubling recursion. For a density input the gap with list index $j$ has length $j+1$. `off_ordered` takes an iterated sum, with exactly the diagonal $i=j$ removed."""),
    "prop:affinity": ("Tilted affinity", """
        Binary.parts_sum Binary.part_odd Binary.support_path Binary.Track.formula
        Binary.shift_sum Binary.bad_fast Binary.box_mem Binary.goodSum_fast Binary.joint_fast
        """, r"""`Binary.joint` is the sum over $v$ of the geometric mean of the two tilted masses at $v$ and $3v+1$. `Fast` means a geometric upper bound with a base strictly between zero and one. The bound on bad words uses the count of ones and an intercept divided by the matching power of three."""),
    "lem:paths": ("Path bounds", """
        Binary.Edge.unique Binary.Edge.back Binary.Edge.parity Binary.Edge.safe Binary.Track.safe
        Binary.row_bound Binary.col_bound Binary.power_gap Binary.cover_score Binary.paired_sum
        """, r"""In `paired_sum` choose the score at parameter 1 on pairs of words reaching the terminal set and zero otherwise. The state is unique for a given starting state and sequence of labels. `Safe` excludes the identity, and the normalization of the exponents is a field of `State`."""),
    "lem:clock": ("Comparison of squares", """
        Binary.recover Binary.rank_bound Binary.grain_sq Binary.mass_bounds Binary.hybrids_mean
        Binary.spent_bound Binary.clock_mass_sq Binary.remainder Binary.quadratic
        Binary.collision_poly Binary.shallow Binary.high_point
        """, r"""`Binary.hybrids` defines the sum recursively, with `deep` for the part preceded by $k$ tilted gaps. The formal proof only needs the upper bound for the sum over finitely many durations. It includes depth zero."""),
    "lem:rim": ("A polynomial moment bound", """
        Binary.twin_slice Binary.twin_mean Binary.shape_fast Binary.rim_bound Binary.polynomial
        """, r"""The geometric bound controls all $n,k$ with `scale (n+1)` equal to $n+2$. The Cauchy–Schwarz step uses the harmless rounded constant 2 in place of $\sqrt3$. `polynomial` supplies one positive exponent below one."""),
    "prop:product": ("Higher interaction limits", """
        Binary.half_mean Binary.bridge_rapid Binary.change_rapid mixed_powers pairMoment_of_mixing
        mixed_cauchy off_power off_diff Adic.affine_limit Adic.mixed_exists Adic.off_exists
        Results.moments Results.products
        """, r"""The same $\delta$ works for the uniform bound, both power-integrable limits and both integral errors. `Adic.Strong` includes integrability, integrability of the error powers and their rapid decay. Almost sure convergence is included separately. `Adic.affine_limit` handles the composed argument $3x+1$."""),
    "prop:entropy": ("Bounds from geometric gap laws", """
        Adic.iid_first_law Adic.iid_offset_law Adic.iid_expect Adic.residue_expect
        Entropy.row_series Entropy.geom_total Entropy.geometric_gaps Entropy.law_probability
        Entropy.geometric_expect Entropy.law_cylinder Entropy.density_iff
        Entropy.half_density Entropy.regular_of_density
        Entropy.cover_mean Entropy.charge_mean Entropy.tangent Entropy.rare_shift
        Entropy.rare_small Entropy.loss_small Entropy.accumulated
        Entropy.improved_overlap Entropy.improved_deficit Entropy.divergence_pos
        Entropy.critical_unique Entropy.critical_value Entropy.balanced
        Entropy.rate_witness Entropy.upper Entropy.lower Entropy.sandwich
        Entropy.approach Entropy.limits Entropy.deficit_lower Entropy.deficit_upper
        Entropy.example_cost Entropy.critical_bracket Entropy.critical_cost
        Results.entropy_threshold Results.entropy_upper Results.entropy_lower
        Results.entropy_limits Results.entropy_ceiling Results.density_example
        """, r"""The argument `b` is $\eta$ in the paper. `row_series` has gap $e=j+1$ with mass $\theta(1-\theta)^j$. `geometric_gaps` identifies the independent coordinates. `law_cylinder` computes the masses of the infinite series modulo every power of three. `density_iff` proves that `HasDensity` is equivalent to absolute continuity of this law with respect to Haar measure. `regular_of_density` proves the $L^1$ Cauchy criterion. `half_density` proves the hypothesis at $\theta=1/2$. The upper bound and its numerical specialization are unconditional. `entropy_lower` takes one density, and `entropy_limits` takes a sequence below the threshold converging to it, with a density at each term. `density_example` needs only the density at $110539/200000$. This last premise is the part of [cassian_mahler, Theorem 2(2)](https://rstation.ai/problems/collatz/papers/422) used in the illustration. Its proof is external. The logarithm intervals are proved in Lean."""),
    "thm:front": ("An upper bound at the entropy threshold", """
        Front.speed_gt Front.exponent_range Front.correction_eq Front.jump_exp
        Front.jump_log Front.trial_step Front.step_height
        Front.Evolution.predecessor Front.Evolution.diff_step Front.Evolution.sobolev
        Front.Evolution.fourth Front.Evolution.moment_step Front.Evolution.mass_split
        Front.Evolution.point_bound Front.Evolution.errors_sum Front.Evolution.moments
        Front.Evolution.flat Front.Evolution.wall_step Front.Evolution.wall_strip
        Front.Evolution.near Front.cutoff Front.slicing Front.moment_bound
        Front.small_rate Front.prefix_mean Front.prefix_bound Front.prefix_step
        Front.exact_coarse Front.psi_step Front.mixed_cut Front.cost_fast Front.psi_bound
        Front.fractional Front.scaled_estimate Front.pick_index Front.index_bound
        Front.sharp_overlap Front.sharp_deficit Results.tilted_cutoff
        Results.tilted_moments Results.logarithmic_upper
        """, r"""The entropy equation centers the two moves in `step_height`. Both inequalities are needed for `diff_step`. The summation grid has an arbitrary real translate. The translate at the preceding level is shifted by $c$. `rad n` is $\sqrt{n+1}$ and `wall_strip` compares $u_j$ after multiplication by $(n+1)^2$. The estimate `tilted_cutoff` uses the exponential form of $4^{-z}$ and $4^{-s_*z}$. `tilted_moments` covers every $0<p<s_*$. For the prefix estimate `Front.p` is fixed at $2/3$. `exact_coarse` keeps the factor from the sum of the powers of the individual prefix weights. The upper bound in `logarithmic_upper` is valid for $H>1$ and every $n\ge m\ge2$, without any assumption of absolute continuity."""),
    "lem:charge": ("Truncation error", """
        spill_bounds spill_zero capped_balance spill_estimate Height.excess_balance
        Height.charge_nn Height.charge_decay
        """, r"""`spill` is one third of the difference of the four terms in the formula for $D_t$. `charge` averages this expression at $t=e^x$. The exponential estimate uses `Results.moments`."""),
    "lem:half": ("Half-line comparison", """
        Height.strict_cap Height.half_line
        """, r"""Take the upper bound on the initial strip as the comparison constant. Subtraction of a linear function with positive slope gives the strict inequality."""),
    "lem:cancel": ("Uniform error of the Gaussian approximation", """
        Gaussian.psi_int Gaussian.scale_call Gaussian.scale_bias Gaussian.call_change
        Gaussian.bias_change Gaussian.cancellation Edge.profile_step Edge.profile_defect
        """, r"""`Edge.profile_defect` holds for every real value of the free constant and every $x$, starting with $n=1$. The derivative estimates are uniform in the standardized position."""),
    "lem:pulse": ("A decaying supersolution", """
        Edge.concave_ratio Edge.rational_drop Edge.kernel_barrier Edge.pulse_barrier
        Edge.pulse_pos Edge.pulse_explicit Edge.pulse_vanishes
        """, r"""The supersolution uses the constants 64, 5 and $7/8$. The polynomial positivity check is performed before the strip comparison. `pulse_explicit` retains the factor $1/5$."""),
    "lem:replace": ("Branch replacement", """
        Increment.walk_squares Increment.unscaled_bound Increment.uniform Increment.weight_bound
        Increment.weight_step Increment.weight_project Increment.concentrated Increment.fee_rapid
        Increment.cell_log Increment.branch_cost Increment.merged Increment.budget_rapid
        Increment.probe_step Increment.statistic_limit
        """, r"""`Control` includes both the size and Lipschitz bounds on the specified interval. `probe_step` is the finite-depth estimate with the common rapid error `budget`. All tests at each fixed level pass to the tilted limit via `statistic_limit`. Equivalently the tilted step has no normalization error."""),
    "lem:extrema": ("Extreme phases", """
        Increment.Grid.stair_bounds Increment.Grid.stair_order Increment.Grid.soft_translate
        Increment.Grid.soft_bracket Increment.Grid.soft_lip Increment.Grid.quad_order
        Increment.Grid.quad_step Increment.Grid.quad_control Increment.Grid.smooth_change
        Increment.Grid.soft_compare Increment.Grid.curve_compare Increment.Grid.widths
        Increment.Grid.transfers Increment.Grid.move_extremum Increment.Grid.choose_t
        Increment.Grid.bias_step Increment.Grid.second_near_extremum Increment.Grid.mean_bound
        """, r"""For $s=\pm1$, `extremum` is the supremum of the signed mean and `spreadAt` is its difference from the value at one phase. The tilted and finite laws obey the same estimates. `widths` chooses a positive rapid width with a rapid error after division. `transfers` allows the test to vary with the level. `second_near_extremum` retains the centered second moment with a coefficient $2R_j$ of the spread, where `boxSize j` is $(D_1+3)(j+1)$."""),
    "lem:normal": ("Lattice correction", """
        Increment.nb_formula Increment.nb_ratio Increment.total Increment.average Increment.second
        Increment.point_mean Increment.point_second Increment.Grid.taylor
        Increment.Grid.numerator Increment.Grid.pulse_step Increment.Grid.cancellation
        Increment.Grid.residual Increment.Grid.rec_coeff Increment.Grid.rec_zero
        Increment.Grid.principle Increment.Grid.endpoint Increment.Grid.lattice
        Increment.Grid.clock_eq Increment.Grid.clock_cell Increment.Grid.clock_above
        Increment.Grid.round Increment.Grid.clock_round Increment.Grid.unit_two
        Increment.Grid.lattice_tail
        """, r"""`nb` is specified by the first-trial recursion. `nb_formula` proves the binomial expression. The mass ratio gives a second-order difference equation at strict lattice cuts. `pulse_step` and `principle` compare both signs against the rational function $1/(6+z^2)$. `clock_round` uses the normal expansion at the rounded position. `lattice_tail` gives the strict tail at the unrounded position by specializing `cell_expansion` at depth zero. The lattice step in centered coordinates is $3/2$."""),
    "lem:restart": ("Comparison at level k", """
        Increment.kernel_rec Increment.full_comparison Increment.Grid.height_wave
        Increment.Grid.height_tilt Increment.Grid.mixed_zero Increment.Grid.mixed_exact
        Increment.Grid.slopeCut_between Increment.Grid.slopeCut_control Increment.Grid.smear_step
        Increment.Grid.accumulate Increment.Grid.restart Increment.Grid.bracket_dist
        Increment.Grid.cost Increment.Grid.center_mixed
        """, r"""`mixed p k n` uses the original log scale with $m=n+k$. `center_mixed` passes to the threshold $\mu m+\sigma x$. `Bracket` uses two one-sided translates and includes atoms at the cut. In `cost` the comparison error is $C/m+\sqrt m\,e'_k$ and the same sequence works for both signs and all extra depths."""),
}

HEAD = r"""# Verification index

## Scope

The [paper](paper/main.tex) has 22 numbered mathematical results. Each entry below lists the Lean declarations proving it or giving its components. [Theorems 1.1–1.5, Corollary 1.6 and Theorem 6.2](lean/Energy.lean) take no unproved analytic theorem or finite certificate as an input. Proposition 6.1 gives an unconditional upper bound and two implications. Only the numerical application of its lower bound uses an external density theorem. Numerical examples in the [row check](checks/rows.py) and [finite phase calculation](checks/phases.py) are separate.

The bound for [individual residues](README.md#individual-residues) at the end of Section 1 follows from the parity weights and [Lemma 4.1](#r4-1). This unnumbered deduction has no separate Lean proof.

The principal imported result is [Trevor Morris's proof of Tao's fine-scale mixing theorem](https://github.com/gotrevor/tao-collatz/blob/@MORRIS@/TaoCollatz/Sec6/MixingFromDecay.lean). [Energy.Tao](lean/Energy/Tao.lean) identifies the finite distribution and applies the theorem at depths $n+1,n$. This supplies `verified_mixing`. [Energy.Moment.Upgrade](lean/Energy/Moment/Upgrade.lean) proves `PairMoment` from `Mixing`, and [Energy.Tail.Limits](lean/Energy/Tail/Limits.lean) proves `CriticalTail`. The exact strict tail for Haar measure is in [Energy.Adic.Tail](lean/Energy/Adic/Tail.lean). Neither a renewal theorem for the tail nor a hypothesis on the growth of the energy is needed.

### Conventions

| Paper | Lean | Interpretation |
|---|---|---|
| $Y$, $\rho$, $\lambda$ | `Adic.offset`, `Adic.density`, `Adic.haar` | The first summand has index zero. The infinite series lives in the 3-adic integers. Haar measure has mass one on the entire ring. |
| $\rho_n$, $r_n$ | `rho n`, `tilt n` | Natural arguments, periodic modulo $3^n$. Divide by $3^n$ to obtain masses. |
| $\langle f\rangle$, $E_m$ | `rowMean n f`, `coarse n m f` | Means on the full quotient and on classes modulo $3^m$. `gap` is the mean absolute difference. |
| $L,P$ | `send (1/2) n`, `send (1/4) n` | The argument $n$ is the input level. `walk` iterates a fixed operator. |
| $\mathcal C_n,\Delta_n,W_n$ | `collision`, `increment`, `rowDiff` | The trivial character contributes one. `primitiveEnergy n` uses modulus $3^{n+1}$. |
| $Q_n,J_n$ | `pair n`, `off n` | Levels $n,n+1$. The two limit functions are `Adic.mixed` and `Adic.offLimit`. |
| $\mathcal D,\mathcal D_0,B_m$ | `slope`, `intercept`, `localConstant m` | `slope` is the initial increment plus the sum of its changes. Both defining series converge absolutely. |
| $V_{n,m}$, $S_m(H)$, $S(H)$ | `totalVariation m d`, `overlap H m`, `overlapLimit H` | $n=d+m$. The conditional experiment is specified in [Conditioning](lean/Energy/Adic/Conditioning.lean) and [Tilted](lean/Energy/Adic/Tilted.lean). |
| $f_{\theta,j}, h(\theta), \mathcal I(\theta)$ | `Entropy.row θ j`, `gapEntropy θ`, `divergence θ` | The parameter is the probability of gap one. `FromBelow` requires a sequence of parameters strictly below the specified point. |
| $s_*,\Lambda_j,T(H)$ | `Front.exponent t`, `scaleAt t j`, `center t H` | $t=\theta_*$. The double logarithm is subtracted. `Front.speed t` is $s_*\log 4$. |
| $\mu,\sigma,\alpha$ | `drift`, `Height.sigma`, `Height.alpha` | All logarithms are natural. |
| $\kappa,\Gamma,\gamma$ | `Height.kappa`, `Height.finitePart`, `Height.finitePart - Height.kappa` | The hard cut includes equality. The tail uses a strict inequality. |
| $G_n,T_n,A_n$ | `Height.window`, `Height.excess`, `Height.above` | The real argument is the log threshold. `Adic.clipped` and `Adic.hard` use the threshold itself. |
| $\mathcal N_n(x;\beta)$, $d_n$ | `Edge.profile β n x`, `Height.logDistance n` | The latter uses the CDF at every real threshold for $\log\rho_n/n$. |
| $p_{m,d}$, $X_m$ | `Increment.weight d m`, `Increment.value m` | The proof uses the square of the difference at depth $m+d$, projected to depth $m$ and divided by its full mass. For the limiting law use `tilt m`. |
| $\xi_d$, $\delta_{m,d}$ | `Increment.shift`, `Increment.Grid.distance` | The first argument of `shift` is the sequence of rows. The distance compares the whole strict tail with the Gaussian survival function at every threshold. |
| $\{x\}_h$, $G_k$, $a_{k,d}$ | `Increment.Grid.phase`, `phaseSum`, `phaseMean` | `Int.fract` takes values in $[0,1)$, so `phase` is $(3/2)\operatorname{fract}(x/(3/2))\in[0,3/2)$. The least allowed lattice point is used, including equality. |
| $\delta^s_{m,d}$, $\mathcal K^s_{k,d}$, $\mathcal K^s_d$ | `Increment.Grid.directed`, `sidePeak`, `sideLimit` | $s=1$ measures the excess of the strict upper tail and $s=-1$ measures its shortfall. |
| $U,L,w,H$ in Corollary 1.6 | `Increment.Grid.extremum`, `stationary`, `crest` | $U$ uses the sign $1$ and $L$ is the negative of the extremum for $-1$. |
| $B_*$, $\mathcal K_{k,d}$, $\mathcal K_d$ | `Increment.Grid.corr` divided by two, `peak`, `limitPeak` | `peak` uses pairs of real arguments. `limitPeak` is the initial value plus the sum of the successive changes. The bound `floorConstant` is independent of the extra depth. |

`Rapid` uses every nonnegative integer power of $n+1$. Taking an integer at least $A$ gives the stated real power. `LogRapid` uses every nonnegative integer power of $\log m$ for all sufficiently large $m$, uniformly over $d$. Convergence in `Edge.Vanishes` means that for every positive tolerance there are $N,X$ working for all $n\ge N$ and $x\ge X$. Rates with unspecified constants do not give a certified numerical approximation to $\mathcal D$, $\mathcal D_0$ or the limiting constants in Theorems 1.4 and 1.5.

### Checks

* [Statement links](results/claims.tsv) and [Lean checks](lean/Audit/Main.lean) record the SHA256 of each TeX statement after whitespace normalization. The Lean file also records the digest of the full TeX source with LF line endings.
* [Definitions](lean/Audit/Definitions.lean) prints the principal objects. [Contracts](lean/Audit/Contracts.lean) tests the types and normalizations separately. [Closure](lean/Audit/Closure.lean) enumerates visible declarations including generated ones, checks their axiom dependencies and checks which public statements mention the three intermediate analytic propositions or the three density conditions through definitions and types.
* [Axiom reports](results/axioms.tsv), [verification records](results/README.md) and [reproduction instructions](checks/README.md) cover the additional checks. The links and digests locate the evidence. The comparison of the mathematical meaning of a statement in prose with its Lean formulation requires reading both.

## Numbered results
"""

UPSTREAM = ["TaoCollatz.fine_scale_mixing", "TaoCollatz.syracZ", "TaoCollatz.geomHalf", "PMF.iid"]
DEFS = """
Adic.gaps Adic.term Adic.offset Adic.residue Adic.measurableSpace Adic.borelSpace
Adic.haar Adic.density Adic.cylinder
Adic.copies Adic.agree Adic.identical Adic.conditioned Adic.tiltedGap Adic.Strong
Adic.mixed Adic.offLimit Adic.clipped Adic.hard Adic.upper
rho prob rowMean coarse branch Step send tilt collision increment rowDiff wave
slope intercept part pair off drift Rapid Fast Mixing PairMoment CriticalTail
primitiveEnergy fourier Binary.joint Binary.State Binary.Edge Binary.Track Binary.pot
Binary.hybrids Binary.deep observed localConstant totalVariation overlap overlapLimit
Entropy.row Entropy.divergence Entropy.gapEntropy Entropy.Critical
Entropy.geomWeight Entropy.geomGap Entropy.productGaps Entropy.law
Entropy.HasDensity Entropy.Regular Entropy.FromBelow Entropy.factor Entropy.rare
Front.speed Front.exponent Front.correction Front.scaleAt Front.center Front.trial
Front.Evolution Front.atThreshold Front.height Front.wall Front.prefixPower Front.psi
Overlap.rate LogRapid Height.fixed Height.kappa Height.finitePart Height.excess Height.above
Gaussian.psi Gaussian.upper Gaussian.pdf Gaussian.bias Edge.profile Edge.coord Edge.base
Edge.edgeConstant Edge.Vanishes Height.logCDF Height.uniformCDF Height.logDistance
Adic.squareDiff Increment.unscaled Increment.weight Increment.value Increment.waveTail
Increment.tiltedTail Increment.Family Increment.statistic Increment.shiftAt Increment.change
Increment.shift Increment.Grid.distance Increment.smoothTail
Increment.expansion Increment.step Edge.unit Gaussian.h₁ Increment.kernel Increment.nb
Increment.probe Increment.radius Increment.Control Increment.Grid.phase Increment.Grid.phaseSum
Increment.Grid.phaseMean Increment.Grid.corr Increment.Grid.lead Increment.Grid.profileAt
Increment.Grid.peak Increment.Grid.jump Increment.Grid.limitPeak Increment.Grid.floorConstant
Increment.Grid.soft Increment.Grid.boxSize Increment.Grid.safe Increment.Grid.secondBias
Increment.Grid.extremum Increment.Grid.spreadAt Increment.Grid.curve Increment.Grid.Transfer
Increment.Grid.op Increment.Grid.clock Increment.Grid.prediction Increment.Grid.mixed
Increment.Grid.Bracket Increment.Grid.short Increment.Grid.quadraticResponse
Increment.Grid.directed Increment.Grid.sidePeak Increment.Grid.sideJump Increment.Grid.sideLimit
Increment.Grid.fromLeft Increment.Grid.fromRight Increment.Grid.stationary Increment.Grid.crest
Increment.Grid.evaluate
""".split()
STATEMENT = re.compile(
    r"\\begin\{(theorem|proposition|lemma|corollary)\}(?:\[(.*?)\])?\s*"
    r"\\label\{([^}]+)\}.*?\\end\{\1\}", re.S)


def statements(tex: str):
    require(not re.search(r"(?m)^\s*%.*\\(?:section|begin|end)\{", tex),
            "Check the statement parser for commented material")
    envs = re.findall(r"\\begin\{(theorem|proposition|lemma|corollary)\}", tex)
    items = list(STATEMENT.finditer(tex))
    require(len(items) == len(envs) == len(ITEMS) and
            [m[3] for m in items] == list(ITEMS), "Check numbered results and labels")
    section, index = 0, 0
    for m in items:
        pre = tex[:m.start()]
        number = pre.count(r"\section{")
        if number != section:
            section, index = number, 0
        index += 1
        yield (f"{section}.{index}", m[1].title(), m[3], pre.count("\n")+1,
               digest(" ".join(m[0].split())))


def pair(name):
    return [f"#check {name}", f"#print axioms {name}"]


def generate(write=False):
    modules, decls = inventory()
    tex = read(TEX)
    claim = [("number", "kind", "label", "TeX_line", "statement_SHA256", "declaration",
              "Lean_source", "line")]
    main = ["import Energy", "", "/-! Generated by checks/verification_index.py. -/", "",
            "-- Complete TeX SHA256 with LF line endings: " + digest(tex)]
    doc = [HEAD.replace("@MORRIS@", MORRIS).rstrip()]
    links = {}
    for number, kind, label, tex_line, sha in statements(tex):
        title, names, description = ITEMS[label]
        main.append("")
        pos = len(main)+1
        main.extend([f"-- {number} {label} | {title}", f"-- Normalized statement SHA256: {sha}"])
        refs = []
        for short in names.split():
            name = "Energy." + short
            require(name in decls, f"Unknown declaration {name}")
            _, path, i = decls[name]
            p = path.relative_to(ROOT).as_posix()
            refs.append(f"[`{short}`]({p}#L{i})")
            claim.append((number, kind, label, tex_line, sha, name, p, i))
            main.extend(pair(name))
            links.setdefault(name, []).append(number)
        doc.extend(["", f'<a id="r{number.replace(".", "-")}"></a>', "",
                    f"### {kind} {number} · {title}", "",
                    f"[`{label}`](paper/main.tex#L{tex_line}) · [Audit](lean/Audit/Main.lean#L{pos})",
                    "", description, "", " · ".join(refs)])
    results = {n for n in decls if n.startswith("Energy.Results.")}
    require(results <= links.keys(), f"Unlinked main results {sorted(results-links.keys())}")
    definitions = ["import Energy", "", "/-! Definitions and prior results at the interface. -/"]
    names = UPSTREAM + ["Energy." + k for k in DEFS]
    for name in names:
        require(name in decls or name in UPSTREAM, f"Missing definition {name}")
        definitions.extend(["", *pair(name)])
        if name != UPSTREAM[0]:
            definitions.append(f"#print {name}")
    store(AUDIT / "Main.lean", "\n".join(main)+"\n", write)
    store(AUDIT / "Definitions.lean", "\n".join(definitions)+"\n", write)
    store(REPORT / "claims.tsv", table(claim), write)
    store(ROOT / "verification.md", "\n".join(doc)+"\n", write)
    print(f"{len(ITEMS)} numbered results, {len(links)} linked declarations, "
          f"{len(results)} main results, {len(names)-1} declarations selected for #print.")
    return modules, decls, links, names


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate index and tables")
    generate(parser.parse_args().write)
