# Verification index

## Scope

The [paper](paper/main.tex) has 22 numbered mathematical results. Each entry below lists the Lean declarations proving it or giving its components. [Theorems 1.1–1.5, Corollary 1.6 and Theorem 6.2](lean/Energy.lean) take no unproved analytic theorem or finite certificate as an input. Proposition 6.1 gives an unconditional upper bound and two implications. Only the numerical application of its lower bound uses an external density theorem. Numerical examples in the [row check](checks/rows.py) and [finite phase calculation](checks/phases.py) are separate.

The bound for [individual residues](README.md#individual-residues) at the end of Section 1 follows from the parity weights and [Lemma 4.1](#r4-1). This unnumbered deduction has no separate Lean proof.

The principal imported result is [Trevor Morris's proof of Tao's fine-scale mixing theorem](https://github.com/gotrevor/tao-collatz/blob/907302e6dcf796ad64261d668b18b12fecdd7096/TaoCollatz/Sec6/MixingFromDecay.lean). [Energy.Tao](lean/Energy/Tao.lean) identifies the finite distribution and applies the theorem at depths $n+1,n$. This supplies `verified_mixing`. [Energy.Moment.Upgrade](lean/Energy/Moment/Upgrade.lean) proves `PairMoment` from `Mixing`, and [Energy.Tail.Limits](lean/Energy/Tail/Limits.lean) proves `CriticalTail`. The exact strict tail for Haar measure is in [Energy.Adic.Tail](lean/Energy/Adic/Tail.lean). Neither a renewal theorem for the tail nor a hypothesis on the growth of the energy is needed.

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

<a id="r1-1"></a>

### Theorem 1.1 · Energy and increments

[`thm:energy`](paper/main.tex#L167) · [Audit](lean/Audit/Main.lean#L7)

`Adic.offset_density` identifies the Borel law of the infinite series. The cylinder integral and the convergence of the rows are in `density_law`. `increment_diff` and `primitive_parseval` use depth $n+1$ for the new information. `intercept` includes the initial energy 1. The formula relating `slope` and `kappa` is algebraic by definition. The substantive identification with the strict Haar tail and both finite parts is in `critical_law`.

[`Adic.iid_gaps`](lean/Energy/Adic/Series.lean#L190) · [`Adic.offset_hasSum`](lean/Energy/Adic/Series.lean#L37) · [`Adic.offset_mod`](lean/Energy/Adic/Series.lean#L71) · [`Adic.first_law`](lean/Energy/Adic/Series.lean#L117) · [`Adic.offset_law`](lean/Energy/Adic/Series.lean#L129) · [`syracZ_eq`](lean/Energy/Tao.lean#L28) · [`prob_syracZ`](lean/Energy/Tao.lean#L67) · [`oscill_masses`](lean/Energy/Tao.lean#L78) · [`verified_mixing`](lean/Energy/Tao.lean#L122) · [`Adic.offset_density`](lean/Energy/Adic/Series.lean#L175) · [`Results.density_law`](lean/Energy.lean#L31) · [`Adic.integral_read`](lean/Energy/Adic/Haar.lean#L56) · [`increment_diff`](lean/Energy/Inputs.lean#L50) · [`increment_pos`](lean/Energy/Inputs.lean#L58) · [`Results.slope_formula`](lean/Energy.lean#L57) · [`Results.scalar_expansion`](lean/Energy.lean#L64) · [`positive_overlap`](lean/Energy/Limits.lean#L196) · [`full_parseval`](lean/Energy/Fourier.lean#L20) · [`primitive_parseval`](lean/Energy/Fourier.lean#L41) · [`Results.primitive_expansion`](lean/Energy.lean#L74) · [`Height.constant_limit`](lean/Energy/Tail/Limits.lean#L61) · [`Adic.fixed_eq`](lean/Energy/Adic/Tail.lean#L29) · [`Adic.clipped_limit`](lean/Energy/Adic/Tail.lean#L40) · [`Adic.haar_tail`](lean/Energy/Adic/Tail.lean#L99) · [`Adic.hard_limit`](lean/Energy/Adic/Tail.lean#L149) · [`Results.critical_law`](lean/Energy.lean#L219)

<a id="r1-2"></a>

### Theorem 1.2 · Local energy

[`thm:local`](paper/main.tex#L215) · [Audit](lean/Audit/Main.lean#L62)

`wave n` is the square of the signed difference. The first error majorant is the absolute tail of `defectCost`. The second adds the scalar error at the initial depth. `local_bound` bounds the norm of each summand by `projectionError` independently of the observed depth. `observed m d` has full depth $d+m$.

[`wave_step`](lean/Energy/Squares.lean#L90) · [`wave_error`](lean/Energy/Squares.lean#L94) · [`cost_rapid`](lean/Energy/Squares.lean#L179) · [`walk_project`](lean/Energy/Transfer.lean#L237) · [`Results.square_transport`](lean/Energy.lean#L78) · [`projected_wave`](lean/Energy/Limits.lean#L98) · [`observed_sum`](lean/Energy/Limits.lean#L281) · [`local_bound`](lean/Energy/Limits.lean#L299) · [`local_summable`](lean/Energy/Limits.lean#L311) · [`local_constant_zero`](lean/Energy/Limits.lean#L359) · [`local_constant_mean`](lean/Energy/Limits.lean#L363) · [`Results.local_expansion`](lean/Energy.lean#L86)

<a id="r1-3"></a>

### Theorem 1.3 · Projected collision law

[`thm:tv`](paper/main.tex#L268) · [Audit](lean/Audit/Main.lean#L89)

`Adic.comparison` uses the same full depth for both events. `Small.comparison` checks the two examples preceding the theorem. `Small.one_digit` proves Avitia's one-digit identity directly from the square transfer. `overlapLimit` is the supremum in $m$ at a fixed multiplier. `projection_expansion` covers both formulas uniformly in $d=n-m$. In `overlap_rates` and `deficit_rates` the letter `L` denotes $U$ of the paper. `parameter` proves the rational choice of $s$ and $R$. `projection_limits` applies to every convergent subsequence. The other variation estimates give the fixed-resolution formula and coarser bounds.

[`Adic.agree_mass`](lean/Energy/Adic/Conditioning.lean#L97) · [`Adic.positive_agreement`](lean/Energy/Adic/Conditioning.lean#L101) · [`Adic.conditional_law`](lean/Energy/Adic/Conditioning.lean#L105) · [`Adic.conditional_projection`](lean/Energy/Adic/Conditioning.lean#L113) · [`Adic.list_square`](lean/Energy/Adic/Tilted.lean#L136) · [`Adic.tilted_law`](lean/Energy/Adic/Tilted.lean#L184) · [`Adic.identical_mass`](lean/Energy/Adic/Tilted.lean#L248) · [`Adic.conditional_list`](lean/Energy/Adic/Tilted.lean#L259) · [`Adic.identical_projection`](lean/Energy/Adic/Tilted.lean#L277) · [`Adic.comparison`](lean/Energy/Adic/Tilted.lean#L297) · [`Small.first_rows`](lean/Energy/Small.lean#L41) · [`Small.second_rows`](lean/Energy/Small.lean#L55) · [`Small.one_digit`](lean/Energy/Small.lean#L72) · [`Small.comparison`](lean/Energy/Small.lean#L89) · [`overlap_step`](lean/Energy/Projection/Overlap.lean#L108) · [`overlap_converges`](lean/Energy/Projection/Overlap.lean#L216) · [`Results.overlap_control`](lean/Energy.lean#L119) · [`Overlap.rate_formula`](lean/Energy/Projection/Fractional.lean#L31) · [`Overlap.fractional_bound`](lean/Energy/Projection/Fractional.lean#L159) · [`Overlap.weight_mean`](lean/Energy/Projection/Penalty.lean#L104) · [`Overlap.total_loss`](lean/Energy/Projection/Penalty.lean#L197) · [`Results.overlap_rates`](lean/Energy.lean#L132) · [`Results.variation_expansion`](lean/Energy.lean#L97) · [`Results.variation_overlap`](lean/Energy.lean#L102) · [`short_row`](lean/Energy/Projection/Approximation.lean#L51) · [`perturb_centered`](lean/Energy/Projection/Approximation.lean#L125) · [`Results.projection_expansion`](lean/Energy.lean#L125) · [`Results.projection_law`](lean/Energy.lean#L113) · [`Results.logarithmic_deficit`](lean/Energy.lean#L107) · [`Results.deficit_rates`](lean/Energy.lean#L139) · [`Overlap.parameter`](lean/Energy/Projection/Numeric.lean#L17) · [`Results.projection_limits`](lean/Energy.lean#L146)

<a id="r1-4"></a>

### Theorem 1.4 · Upper endpoint and Kolmogorov distance

[`thm:edge`](paper/main.tex#L350) · [Audit](lean/Audit/Main.lean#L156)

`Edge.Vanishes` quantifies over all sufficiently large $n$ and every real $x$ beyond one common threshold. The strict tail is added back to the excess, with a plus sign. `Edge.edgeConstant` is $\mathcal D_0-\Gamma+\kappa$. `Adic.conditional_cdf` identifies the distribution under the actual conditioning event. The second limit subtracts the first term before multiplying by $n$.

[`Height.excess_eq`](lean/Energy/Height.lean#L148) · [`Height.above_eq`](lean/Energy/Height.lean#L159) · [`Edge.strip_compare`](lean/Energy/Edge/Operator.lean#L182) · [`Edge.wash_out`](lean/Energy/Edge/Operator.lean#L280) · [`Edge.remainder_left`](lean/Energy/Edge/Profile.lean#L125) · [`Edge.remainder_right`](lean/Energy/Edge/Profile.lean#L141) · [`Edge.excess_profile`](lean/Energy/Edge/Profile.lean#L240) · [`Edge.moving_tail`](lean/Energy/Edge/Profile.lean#L353) · [`Edge.strict_profile`](lean/Energy/Edge/Profile.lean#L378) · [`Edge.Vanishes.tendsto`](lean/Energy/Edge/Operator.lean#L256) · [`Results.edge_laws`](lean/Energy.lean#L226) · [`Edge.peak_value`](lean/Energy/Edge/Kolmogorov.lean#L236) · [`Adic.conditional_cdf`](lean/Energy/Adic/Conditioning.lean#L127) · [`Height.log_cdf_sum`](lean/Energy/Distribution.lean#L21) · [`Height.uniform_cdf_sum`](lean/Energy/Distribution.lean#L36) · [`Height.log_distance_eq`](lean/Energy/Distribution.lean#L48) · [`Results.kolmogorov_law`](lean/Energy.lean#L233)

<a id="r1-5"></a>

### Theorem 1.5 · Gaussian law for the increments

[`thm:increments`](paper/main.tex#L409) · [Audit](lean/Audit/Main.lean#L193)

`Adic.square_total` gives the mass before projection. The integral identities include the strict cut and any real test in centered coordinates. `Increment.Family` includes every extra depth and the tilted limit. `increment_center` gives a uniform rapid majorant and rapid convergence in the second index. `increment_smoothing` is uniform in the translation and both depths. `lattice_constant` proves absolute convergence of the changes in the finite coefficients, the two rapid estimates and the positive bound. `precise` retains the distance from the signed extremum until the supremum is taken. `increment_gaussian` gives the unsmoothed Kolmogorov distance with one error bound $C/m$ for both families.

[`Adic.square_total`](lean/Energy/Increment/Integral.lean#L21) · [`Adic.wave_statistic`](lean/Energy/Increment/Integral.lean#L38) · [`Adic.tilt_statistic`](lean/Energy/Increment/Integral.lean#L46) · [`Adic.wave_cut`](lean/Energy/Increment/Integral.lean#L51) · [`Adic.tilt_cut`](lean/Energy/Increment/Integral.lean#L65) · [`Increment.weight_error`](lean/Energy/Increment/Law.lean#L41) · [`Increment.tail_limit`](lean/Energy/Increment/Law.lean#L72) · [`Increment.centered_lip`](lean/Energy/Increment/Adjoint.lean#L118) · [`Increment.centered_step`](lean/Energy/Increment/Adjoint.lean#L58) · [`Increment.deviations`](lean/Energy/Increment/Adjoint.lean#L146) · [`Increment.stabilized`](lean/Energy/Increment/Center.lean#L71) · [`Increment.shift_limit`](lean/Energy/Increment/Center.lean#L106) · [`Increment.upper_step`](lean/Energy/Increment/Jet.lean#L57) · [`Increment.poly_scale`](lean/Energy/Increment/Jet.lean#L85) · [`Increment.smooth_step`](lean/Energy/Increment/Jet.lean#L154) · [`Increment.stage_bound`](lean/Energy/Increment/Smoothing.lean#L117) · [`Increment.stage_residual`](lean/Energy/Increment/Smoothing.lean#L125) · [`Increment.smoothing`](lean/Energy/Increment/Smoothing.lean#L175) · [`Increment.smooth_expansion`](lean/Energy/Increment/Center.lean#L149) · [`Increment.Grid.lead_eq`](lean/Energy/Increment/Peak.lean#L57) · [`Increment.Grid.floor_le`](lean/Energy/Increment/Peak.lean#L61) · [`Increment.Grid.peak_control`](lean/Energy/Increment/Extrema.lean#L111) · [`Increment.Grid.diagonal`](lean/Energy/Increment/Peak.lean#L126) · [`Increment.Grid.peak_stabilizes`](lean/Energy/Increment/Stabilize.lean#L45) · [`Increment.Grid.peak_limit`](lean/Energy/Increment/Stabilize.lean#L92) · [`Increment.Grid.peak_bounds`](lean/Energy/Increment/Stabilize.lean#L105) · [`Increment.Grid.resize`](lean/Energy/Increment/Recenter.lean#L17) · [`Increment.Grid.translate_size`](lean/Energy/Increment/Recenter.lean#L41) · [`Increment.Grid.cell_expansion`](lean/Energy/Increment/Precision.lean#L26) · [`Increment.Grid.second_integral`](lean/Energy/Increment/Precision.lean#L63) · [`Increment.Grid.second_expansion`](lean/Energy/Increment/Precision.lean#L70) · [`Increment.Grid.response_bound`](lean/Energy/Increment/Precision.lean#L83) · [`Increment.Grid.spend_spread`](lean/Energy/Increment/Precision.lean#L101) · [`Increment.Grid.precise`](lean/Energy/Increment/Precision.lean#L123) · [`Increment.Grid.match_mean`](lean/Energy/Increment/Discrepancy.lean#L40) · [`Increment.Grid.eliminate_gap`](lean/Energy/Increment/Endpoint.lean#L32) · [`Increment.Grid.bound_lower`](lean/Energy/Increment/Endpoint.lean#L72) · [`Increment.Grid.bound_upper`](lean/Energy/Increment/Endpoint.lean#L54) · [`Increment.Grid.precise_distance`](lean/Energy/Increment/Endpoint.lean#L102) · [`Increment.Grid.sixth_root`](lean/Energy/Increment/Rate.lean#L49) · [`Increment.Grid.sharp_rate`](lean/Energy/Increment/Rate.lean#L96) · [`Results.increment_center`](lean/Energy.lean#L248) · [`Results.increment_smoothing`](lean/Energy.lean#L255) · [`Results.lattice_constant`](lean/Energy.lean#L264) · [`Results.increment_gaussian`](lean/Energy.lean#L274)

<a id="r1-6"></a>

### Corollary 1.6 · The two sides of the Gaussian approximation

[`cor:coefficient`](paper/main.tex#L442) · [Audit](lean/Audit/Main.lean#L286)

`directed` takes the positive part after multiplying the strict upper tail minus the Gaussian tail by $s=\pm1$. The same convention is used for `sidePeak`. Both finite extrema are attained at cells of positive mass, even when all residues are admitted as evaluation points. `fromLeft` includes a whole step for equal phases. `fromRight` uses the actual value at the cut. `increment_coefficients` gives these two witnesses and the formulas for both signs. `tilted_shift` proves monotonicity of the centered tilted mean and a strict lower bound for its limit. In `increment_direction` the eventual depth is independent of the extra depth subject to the common lower bound on the mean shift.

[`Increment.Grid.sidePeak_bounds`](lean/Energy/Increment/Peak.lean#L83) · [`Increment.Grid.side_extremum`](lean/Energy/Increment/Extrema.lean#L99) · [`Increment.Grid.side_comparison`](lean/Energy/Increment/Peak.lean#L110) · [`Increment.Grid.side_stabilizes`](lean/Energy/Increment/Stabilize.lean#L38) · [`Increment.Grid.side_limit`](lean/Energy/Increment/Stabilize.lean#L77) · [`Increment.Grid.converge_side`](lean/Energy/Increment/Stabilize.lean#L55) · [`Increment.Grid.peak_max`](lean/Energy/Increment/Peak.lean#L93) · [`Increment.Grid.limit_max`](lean/Energy/Increment/Stabilize.lean#L70) · [`Increment.Grid.distance_max`](lean/Energy/Increment/CutMetric.lean#L74) · [`Increment.Grid.directed_rate`](lean/Energy/Increment/Rate.lean#L67) · [`Results.increment_sides`](lean/Energy.lean#L292) · [`Increment.Grid.positive_cells`](lean/Energy/Increment/Candidates.lean#L55) · [`Increment.Grid.fromLeft_le`](lean/Energy/Increment/Candidates.lean#L75) · [`Increment.Grid.fromRight_ge`](lean/Energy/Increment/Candidates.lean#L91) · [`Increment.Grid.bracket_by_cells`](lean/Energy/Increment/Candidates.lean#L96) · [`Increment.Grid.finite_extrema`](lean/Energy/Increment/Candidates.lean#L114) · [`Increment.Grid.crest_upper`](lean/Energy/Increment/Formula.lean#L26) · [`Increment.Grid.positive_coefficient`](lean/Energy/Increment/Formula.lean#L61) · [`Increment.Grid.negative_coefficient`](lean/Energy/Increment/Formula.lean#L78) · [`Increment.Grid.evaluate_peak`](lean/Energy/Increment/Formula.lean#L102) · [`Increment.Grid.finite_evaluation`](lean/Energy/Increment/Formula.lean#L108) · [`Results.increment_coefficients`](lean/Energy.lean#L312) · [`Increment.Grid.pair_bound`](lean/Energy/Increment/Sign.lean#L40) · [`Increment.Grid.mean_top`](lean/Energy/Increment/Sign.lean#L53) · [`Increment.Grid.mean_bottom`](lean/Energy/Increment/Sign.lean#L63) · [`Increment.Grid.plus_limit_bound`](lean/Energy/Increment/Sign.lean#L93) · [`Increment.Grid.minus_limit_bound`](lean/Energy/Increment/Sign.lean#L99) · [`Increment.Grid.positive_limit`](lean/Energy/Increment/Sign.lean#L105) · [`Increment.Grid.tilted_point`](lean/Energy/Increment/TiltMean.lean#L32) · [`Increment.Grid.tilt_mono`](lean/Energy/Increment/TiltMean.lean#L80) · [`Increment.Grid.tilt_base`](lean/Energy/Increment/TiltMean.lean#L89) · [`Increment.Grid.tilt_shift`](lean/Energy/Increment/TiltMean.lean#L108) · [`Increment.Grid.shift_eventual`](lean/Energy/Increment/Sign.lean#L135) · [`Increment.Grid.tilt_peak`](lean/Energy/Increment/Sign.lean#L142) · [`Increment.Grid.positive_uniform`](lean/Energy/Increment/Sign.lean#L113) · [`Results.increment_sign`](lean/Energy.lean#L321) · [`Results.tilted_shift`](lean/Energy.lean#L329) · [`Results.increment_direction`](lean/Energy.lean#L336)

<a id="r2-1"></a>

### Lemma 2.1 · Squares

[`lem:squares`](paper/main.tex#L629) · [Audit](lean/Audit/Main.lean#L365)

For a signed input use `quadratic_step` and uniqueness of the doubling recursion. For a density input the gap with list index $j$ has length $j+1$. `off_ordered` takes an iterated sum, with exactly the diagonal $i=j$ removed.

[`step_series`](lean/Energy/Gaps.lean#L21) · [`tilt_series`](lean/Energy/Gaps.lean#L49) · [`quadratic_step`](lean/Energy/Squares.lean#L54) · [`density_step`](lean/Energy/Squares.lean#L81) · [`diagonal_series`](lean/Energy/Gaps.lean#L63) · [`off_ordered`](lean/Energy/Gaps.lean#L74) · [`off_eq`](lean/Energy/Moment/Upgrade.lean#L314) · [`off_mean`](lean/Energy/Moment/Upgrade.lean#L322) · [`increment_pair`](lean/Energy/Inputs.lean#L47)

<a id="r3-1"></a>

### Proposition 3.1 · Tilted affinity

[`prop:affinity`](paper/main.tex#L669) · [Audit](lean/Audit/Main.lean#L386)

`Binary.joint` is the sum over $v$ of the geometric mean of the two tilted masses at $v$ and $3v+1$. `Fast` means a geometric upper bound with a base strictly between zero and one. The bound on bad words uses the count of ones and an intercept divided by the matching power of three.

[`Binary.parts_sum`](lean/Energy/Shift/Readout.lean#L87) · [`Binary.part_odd`](lean/Energy/Shift/Readout.lean#L100) · [`Binary.support_path`](lean/Energy/Shift/Readout.lean#L156) · [`Binary.Track.formula`](lean/Energy/Shift/Graph.lean#L267) · [`Binary.shift_sum`](lean/Energy/Shift/Typical.lean#L50) · [`Binary.bad_fast`](lean/Energy/Shift/Typical.lean#L169) · [`Binary.box_mem`](lean/Energy/Shift/Typical.lean#L294) · [`Binary.goodSum_fast`](lean/Energy/Shift/Readout.lean#L313) · [`Binary.joint_fast`](lean/Energy/Shift/Readout.lean#L385)

<a id="r3-2"></a>

### Lemma 3.2 · Path bounds

[`lem:paths`](paper/main.tex#L733) · [Audit](lean/Audit/Main.lean#L407)

In `paired_sum` choose the score at parameter 1 on pairs of words reaching the terminal set and zero otherwise. The state is unique for a given starting state and sequence of labels. `Safe` excludes the identity, and the normalization of the exponents is a field of `State`.

[`Binary.Edge.unique`](lean/Energy/Shift/Graph.lean#L161) · [`Binary.Edge.back`](lean/Energy/Shift/Graph.lean#L173) · [`Binary.Edge.parity`](lean/Energy/Shift/Graph.lean#L189) · [`Binary.Edge.safe`](lean/Energy/Shift/Graph.lean#L207) · [`Binary.Track.safe`](lean/Energy/Shift/Graph.lean#L255) · [`Binary.row_bound`](lean/Energy/Shift/Row.lean#L277) · [`Binary.col_bound`](lean/Energy/Shift/Column.lean#L58) · [`Binary.power_gap`](lean/Energy/Shift/Column.lean#L82) · [`Binary.cover_score`](lean/Energy/Shift/Column.lean#L84) · [`Binary.paired_sum`](lean/Energy/Shift/Column.lean#L119)

<a id="r4-1"></a>

### Lemma 4.1 · Comparison of squares

[`lem:clock`](paper/main.tex#L866) · [Audit](lean/Audit/Main.lean#L430)

`Binary.hybrids` defines the sum recursively, with `deep` for the part preceded by $k$ tilted gaps. The formal proof only needs the upper bound for the sum over finitely many durations. It includes depth zero.

[`Binary.recover`](lean/Energy/Clock.lean#L54) · [`Binary.rank_bound`](lean/Energy/Clock.lean#L137) · [`Binary.grain_sq`](lean/Energy/Clock.lean#L205) · [`Binary.mass_bounds`](lean/Energy/Clock.lean#L269) · [`Binary.hybrids_mean`](lean/Energy/Clock.lean#L305) · [`Binary.spent_bound`](lean/Energy/Clock.lean#L328) · [`Binary.clock_mass_sq`](lean/Energy/Clock.lean#L353) · [`Binary.remainder`](lean/Energy/Clock.lean#L360) · [`Binary.quadratic`](lean/Energy/Clock.lean#L368) · [`Binary.collision_poly`](lean/Energy/Clock.lean#L384) · [`Binary.shallow`](lean/Energy/Clock.lean#L422) · [`Binary.high_point`](lean/Energy/Clock.lean#L436)

<a id="r4-2"></a>

### Lemma 4.2 · A polynomial moment bound

[`lem:rim`](paper/main.tex#L918) · [Audit](lean/Audit/Main.lean#L457)

The geometric bound controls all $n,k$ with `scale (n+1)` equal to $n+2$. The Cauchy–Schwarz step uses the harmless rounded constant 2 in place of $\sqrt3$. `polynomial` supplies one positive exponent below one.

[`Binary.twin_slice`](lean/Energy/Moment/Shells.lean#L56) · [`Binary.twin_mean`](lean/Energy/Moment/Shells.lean#L79) · [`Binary.shape_fast`](lean/Energy/Moment/Shells.lean#L200) · [`Binary.rim_bound`](lean/Energy/Moment/Shells.lean#L204) · [`Binary.polynomial`](lean/Energy/Moment/Shells.lean#L283)

<a id="r4-3"></a>

### Proposition 4.3 · Higher interaction limits

[`prop:product`](paper/main.tex#L957) · [Audit](lean/Audit/Main.lean#L470)

The same $\delta$ works for the uniform bound, both power-integrable limits and both integral errors. `Adic.Strong` includes integrability, integrability of the error powers and their rapid decay. Almost sure convergence is included separately. `Adic.affine_limit` handles the composed argument $3x+1$.

[`Binary.half_mean`](lean/Energy/Moment/Upgrade.lean#L49) · [`Binary.bridge_rapid`](lean/Energy/Moment/Upgrade.lean#L80) · [`Binary.change_rapid`](lean/Energy/Moment/Upgrade.lean#L186) · [`mixed_powers`](lean/Energy/Moment/Upgrade.lean#L268) · [`pairMoment_of_mixing`](lean/Energy/Moment/Upgrade.lean#L275) · [`mixed_cauchy`](lean/Energy/Moment/Upgrade.lean#L291) · [`off_power`](lean/Energy/Moment/Upgrade.lean#L364) · [`off_diff`](lean/Energy/Moment/Upgrade.lean#L370) · [`Adic.affine_limit`](lean/Energy/Adic/Mixed.lean#L44) · [`Adic.mixed_exists`](lean/Energy/Adic/Mixed.lean#L66) · [`Adic.off_exists`](lean/Energy/Adic/Mixed.lean#L154) · [`Results.moments`](lean/Energy.lean#L29) · [`Results.products`](lean/Energy.lean#L42)

<a id="r6-1"></a>

### Proposition 6.1 · Bounds from geometric gap laws

[`prop:entropy`](paper/main.tex#L1284) · [Audit](lean/Audit/Main.lean#L499)

The argument `b` is $\eta$ in the paper. `row_series` has gap $e=j+1$ with mass $\theta(1-\theta)^j$. `geometric_gaps` identifies the independent coordinates. `law_cylinder` computes the masses of the infinite series modulo every power of three. `density_iff` proves that `HasDensity` is equivalent to absolute continuity of this law with respect to Haar measure. `regular_of_density` proves the $L^1$ Cauchy criterion. `half_density` proves the hypothesis at $\theta=1/2$. The upper bound and its numerical specialization are unconditional. `entropy_lower` takes one density, and `entropy_limits` takes a sequence below the threshold converging to it, with a density at each term. `density_example` needs only the density at $110539/200000$. This last premise is the part of [cassian_mahler, Theorem 2(2)](https://rstation.ai/problems/collatz/papers/422) used in the illustration. Its proof is external. The logarithm intervals are proved in Lean.

[`Adic.iid_first_law`](lean/Energy/Adic/Series.lean#L105) · [`Adic.iid_offset_law`](lean/Energy/Adic/Series.lean#L120) · [`Adic.iid_expect`](lean/Energy/Adic/Tilted.lean#L142) · [`Adic.residue_expect`](lean/Energy/Adic/Tilted.lean#L164) · [`Entropy.row_series`](lean/Energy/Entropy/Density.lean#L112) · [`Entropy.geom_total`](lean/Energy/Entropy/Law.lean#L25) · [`Entropy.geometric_gaps`](lean/Energy/Entropy/Law.lean#L54) · [`Entropy.law_probability`](lean/Energy/Entropy/Law.lean#L48) · [`Entropy.geometric_expect`](lean/Energy/Entropy/Law.lean#L68) · [`Entropy.law_cylinder`](lean/Energy/Entropy/Law.lean#L75) · [`Entropy.density_iff`](lean/Energy/Entropy/Law.lean#L89) · [`Entropy.half_density`](lean/Energy/Entropy/Density.lean#L124) · [`Entropy.regular_of_density`](lean/Energy/Entropy/Density.lean#L87) · [`Entropy.cover_mean`](lean/Energy/Entropy/Orbit.lean#L105) · [`Entropy.charge_mean`](lean/Energy/Entropy/Charge.lean#L118) · [`Entropy.tangent`](lean/Energy/Entropy/Tangent.lean#L21) · [`Entropy.rare_shift`](lean/Energy/Entropy/Rare.lean#L54) · [`Entropy.rare_small`](lean/Energy/Entropy/Rare.lean#L97) · [`Entropy.loss_small`](lean/Energy/Entropy/Loss.lean#L40) · [`Entropy.accumulated`](lean/Energy/Entropy/Loss.lean#L65) · [`Entropy.improved_overlap`](lean/Energy/Entropy/Lower.lean#L51) · [`Entropy.improved_deficit`](lean/Energy/Entropy/Lower.lean#L73) · [`Entropy.divergence_pos`](lean/Energy/Entropy/Critical.lean#L21) · [`Entropy.critical_unique`](lean/Energy/Entropy/Critical.lean#L68) · [`Entropy.critical_value`](lean/Energy/Entropy/Critical.lean#L91) · [`Entropy.balanced`](lean/Energy/Entropy/Critical.lean#L103) · [`Entropy.rate_witness`](lean/Energy/Entropy/Upper.lean#L14) · [`Entropy.upper`](lean/Energy/Entropy/Upper.lean#L24) · [`Entropy.lower`](lean/Energy/Entropy/Limits.lean#L17) · [`Entropy.sandwich`](lean/Energy/Entropy/Sandwich.lean#L58) · [`Entropy.approach`](lean/Energy/Entropy/Limits.lean#L29) · [`Entropy.limits`](lean/Energy/Entropy/Limits.lean#L39) · [`Entropy.deficit_lower`](lean/Energy/Entropy/Bounds.lean#L10) · [`Entropy.deficit_upper`](lean/Energy/Entropy/Bounds.lean#L23) · [`Entropy.example_cost`](lean/Energy/Entropy/Numeric.lean#L14) · [`Entropy.critical_bracket`](lean/Energy/Entropy/Numeric.lean#L63) · [`Entropy.critical_cost`](lean/Energy/Entropy/Numeric.lean#L81) · [`Results.entropy_threshold`](lean/Energy.lean#L156) · [`Results.entropy_upper`](lean/Energy.lean#L165) · [`Results.entropy_lower`](lean/Energy.lean#L172) · [`Results.entropy_limits`](lean/Energy.lean#L179) · [`Results.entropy_ceiling`](lean/Energy.lean#L185) · [`Results.density_example`](lean/Energy.lean#L192)

<a id="r6-2"></a>

### Theorem 6.2 · An upper bound at the entropy threshold

[`thm:front`](paper/main.tex#L1408) · [Audit](lean/Audit/Main.lean#L588)

The entropy equation centers the two moves in `step_height`. Both inequalities are needed for `diff_step`. The summation grid has an arbitrary real translate. The translate at the preceding level is shifted by $c$. `rad n` is $\sqrt{n+1}$ and `wall_strip` compares $u_j$ after multiplication by $(n+1)^2$. The estimate `tilted_cutoff` uses the exponential form of $4^{-z}$ and $4^{-s_*z}$. `tilted_moments` covers every $0<p<s_*$. For the prefix estimate `Front.p` is fixed at $2/3$. `exact_coarse` keeps the factor from the sum of the powers of the individual prefix weights. The upper bound in `logarithmic_upper` is valid for $H>1$ and every $n\ge m\ge2$, without any assumption of absolute continuity.

[`Front.speed_gt`](lean/Energy/Front/Calibration.lean#L34) · [`Front.exponent_range`](lean/Energy/Front/Calibration.lean#L45) · [`Front.correction_eq`](lean/Energy/Front/Calibration.lean#L57) · [`Front.jump_exp`](lean/Energy/Front/Calibration.lean#L67) · [`Front.jump_log`](lean/Energy/Front/Calibration.lean#L74) · [`Front.trial_step`](lean/Energy/Front/Calibration.lean#L142) · [`Front.step_height`](lean/Energy/Front/Calibration.lean#L178) · [`Front.Evolution.predecessor`](lean/Energy/Front/Evolution.lean#L97) · [`Front.Evolution.diff_step`](lean/Energy/Front/Dissipation.lean#L42) · [`Front.Evolution.sobolev`](lean/Energy/Front/Dissipation.lean#L78) · [`Front.Evolution.fourth`](lean/Energy/Front/Dissipation.lean#L144) · [`Front.Evolution.moment_step`](lean/Energy/Front/Moment.lean#L112) · [`Front.Evolution.mass_split`](lean/Energy/Front/Moment.lean#L159) · [`Front.Evolution.point_bound`](lean/Energy/Front/Uniform.lean#L55) · [`Front.Evolution.errors_sum`](lean/Energy/Front/Uniform.lean#L120) · [`Front.Evolution.moments`](lean/Energy/Front/Uniform.lean#L161) · [`Front.Evolution.flat`](lean/Energy/Front/Uniform.lean#L194) · [`Front.Evolution.wall_step`](lean/Energy/Front/Barrier.lean#L30) · [`Front.Evolution.wall_strip`](lean/Energy/Front/Barrier.lean#L90) · [`Front.Evolution.near`](lean/Energy/Front/Barrier.lean#L127) · [`Front.cutoff`](lean/Energy/Front/Calibration.lean#L224) · [`Front.slicing`](lean/Energy/Front/Powers.lean#L21) · [`Front.moment_bound`](lean/Energy/Front/Powers.lean#L71) · [`Front.small_rate`](lean/Energy/Front/Prefix.lean#L27) · [`Front.prefix_mean`](lean/Energy/Front/Prefix.lean#L54) · [`Front.prefix_bound`](lean/Energy/Front/Prefix.lean#L60) · [`Front.prefix_step`](lean/Energy/Front/Prefix.lean#L68) · [`Front.exact_coarse`](lean/Energy/Front/Prefix.lean#L76) · [`Front.psi_step`](lean/Energy/Front/Prefix.lean#L163) · [`Front.mixed_cut`](lean/Energy/Front/Mixed.lean#L18) · [`Front.cost_fast`](lean/Energy/Front/Mixed.lean#L109) · [`Front.psi_bound`](lean/Energy/Front/Mixed.lean#L140) · [`Front.fractional`](lean/Energy/Front/Estimate.lean#L16) · [`Front.scaled_estimate`](lean/Energy/Front/Estimate.lean#L42) · [`Front.pick_index`](lean/Energy/Front/Estimate.lean#L77) · [`Front.index_bound`](lean/Energy/Front/Estimate.lean#L97) · [`Front.sharp_overlap`](lean/Energy/Front/Estimate.lean#L117) · [`Front.sharp_deficit`](lean/Energy/Front/Estimate.lean#L136) · [`Results.tilted_cutoff`](lean/Energy.lean#L201) · [`Results.tilted_moments`](lean/Energy.lean#L207) · [`Results.logarithmic_upper`](lean/Energy.lean#L213)

<a id="r7-1"></a>

### Lemma 7.1 · Truncation error

[`lem:charge`](paper/main.tex#L1653) · [Audit](lean/Audit/Main.lean#L673)

`spill` is one third of the difference of the four terms in the formula for $D_t$. `charge` averages this expression at $t=e^x$. The exponential estimate uses `Results.moments`.

[`spill_bounds`](lean/Energy/Clipping.lean#L108) · [`spill_zero`](lean/Energy/Clipping.lean#L129) · [`capped_balance`](lean/Energy/Clipping.lean#L157) · [`spill_estimate`](lean/Energy/Clipping.lean#L198) · [`Height.excess_balance`](lean/Energy/Height.lean#L99) · [`Height.charge_nn`](lean/Energy/Height.lean#L112) · [`Height.charge_decay`](lean/Energy/Height.lean#L115)

<a id="r7-2"></a>

### Lemma 7.2 · Half-line comparison

[`lem:half`](paper/main.tex#L1694) · [Audit](lean/Audit/Main.lean#L690)

Take the upper bound on the initial strip as the comparison constant. Subtraction of a linear function with positive slope gives the strict inequality.

[`Height.strict_cap`](lean/Energy/Tail/Bounds.lean#L94) · [`Height.half_line`](lean/Energy/Tail/Bounds.lean#L127)

<a id="r8-1"></a>

### Lemma 8.1 · Uniform error of the Gaussian approximation

[`lem:cancel`](paper/main.tex#L1787) · [Audit](lean/Audit/Main.lean#L697)

`Edge.profile_defect` holds for every real value of the free constant and every $x$, starting with $n=1$. The derivative estimates are uniform in the standardized position.

[`Gaussian.psi_int`](lean/Energy/Gaussian/Functions.lean#L119) · [`Gaussian.scale_call`](lean/Energy/Gaussian/Taylor.lean#L211) · [`Gaussian.scale_bias`](lean/Energy/Gaussian/Taylor.lean#L223) · [`Gaussian.call_change`](lean/Energy/Gaussian/Residual.lean#L64) · [`Gaussian.bias_change`](lean/Energy/Gaussian/Residual.lean#L83) · [`Gaussian.cancellation`](lean/Energy/Gaussian/Residual.lean#L105) · [`Edge.profile_step`](lean/Energy/Edge/Operator.lean#L59) · [`Edge.profile_defect`](lean/Energy/Edge/Operator.lean#L72)

<a id="r8-2"></a>

### Lemma 8.2 · A decaying supersolution

[`lem:pulse`](paper/main.tex#L1844) · [Audit](lean/Audit/Main.lean#L716)

The supersolution uses the constants 64, 5 and $7/8$. The polynomial positivity check is performed before the strip comparison. `pulse_explicit` retains the factor $1/5$.

[`Edge.concave_ratio`](lean/Energy/Edge/Operator.lean#L97) · [`Edge.rational_drop`](lean/Energy/Edge/Operator.lean#L107) · [`Edge.kernel_barrier`](lean/Energy/Edge/Operator.lean#L121) · [`Edge.pulse_barrier`](lean/Energy/Edge/Operator.lean#L136) · [`Edge.pulse_pos`](lean/Energy/Edge/Operator.lean#L143) · [`Edge.pulse_explicit`](lean/Energy/Edge/Operator.lean#L152) · [`Edge.pulse_vanishes`](lean/Energy/Edge/Operator.lean#L164)

<a id="r9-1"></a>

### Lemma 9.1 · Branch replacement

[`lem:replace`](paper/main.tex#L1986) · [Audit](lean/Audit/Main.lean#L733)

`Control` includes both the size and Lipschitz bounds on the specified interval. `probe_step` is the finite-depth estimate with the common rapid error `budget`. All tests at each fixed level pass to the tilted limit via `statistic_limit`. Equivalently the tilted step has no normalization error.

[`Increment.walk_squares`](lean/Energy/Increment/Weight.lean#L44) · [`Increment.unscaled_bound`](lean/Energy/Increment/Weight.lean#L91) · [`Increment.uniform`](lean/Energy/Increment/Weight.lean#L116) · [`Increment.weight_bound`](lean/Energy/Increment/Weight.lean#L124) · [`Increment.weight_step`](lean/Energy/Increment/Weight.lean#L140) · [`Increment.weight_project`](lean/Energy/Increment/Concentration.lean#L37) · [`Increment.concentrated`](lean/Energy/Increment/Concentration.lean#L96) · [`Increment.fee_rapid`](lean/Energy/Increment/Cost.lean#L72) · [`Increment.cell_log`](lean/Energy/Increment/Probe.lean#L15) · [`Increment.branch_cost`](lean/Energy/Increment/Probe.lean#L69) · [`Increment.merged`](lean/Energy/Increment/Probe.lean#L116) · [`Increment.budget_rapid`](lean/Energy/Increment/Probe.lean#L181) · [`Increment.probe_step`](lean/Energy/Increment/Probe.lean#L184) · [`Increment.statistic_limit`](lean/Energy/Increment/Center.lean#L42)

<a id="r9-2"></a>

### Lemma 9.2 · Extreme phases

[`lem:extrema`](paper/main.tex#L2100) · [Audit](lean/Audit/Main.lean#L764)

For $s=\pm1$, `extremum` is the supremum of the signed mean and `spreadAt` is its difference from the value at one phase. The tilted and finite laws obey the same estimates. `widths` chooses a positive rapid width with a rapid error after division. `transfers` allows the test to vary with the level. `second_near_extremum` retains the centered second moment with a coefficient $2R_j$ of the spread, where `boxSize j` is $(D_1+3)(j+1)$.

[`Increment.Grid.stair_bounds`](lean/Energy/Increment/Stairs.lean#L14) · [`Increment.Grid.stair_order`](lean/Energy/Increment/Stairs.lean#L19) · [`Increment.Grid.soft_translate`](lean/Energy/Increment/Stairs.lean#L35) · [`Increment.Grid.soft_bracket`](lean/Energy/Increment/Stairs.lean#L53) · [`Increment.Grid.soft_lip`](lean/Energy/Increment/Stairs.lean#L95) · [`Increment.Grid.quad_order`](lean/Energy/Increment/Quadratic.lean#L47) · [`Increment.Grid.quad_step`](lean/Energy/Increment/Quadratic.lean#L76) · [`Increment.Grid.quad_control`](lean/Energy/Increment/Quadratic.lean#L83) · [`Increment.Grid.smooth_change`](lean/Energy/Increment/Quadratic.lean#L96) · [`Increment.Grid.soft_compare`](lean/Energy/Increment/Curve.lean#L40) · [`Increment.Grid.curve_compare`](lean/Energy/Increment/Curve.lean#L80) · [`Increment.Grid.widths`](lean/Energy/Increment/Extrema.lean#L14) · [`Increment.Grid.transfers`](lean/Energy/Increment/Extrema.lean#L68) · [`Increment.Grid.move_extremum`](lean/Energy/Increment/Extrema.lean#L83) · [`Increment.Grid.choose_t`](lean/Energy/Increment/MomentGap.lean#L23) · [`Increment.Grid.bias_step`](lean/Energy/Increment/MomentGap.lean#L38) · [`Increment.Grid.second_near_extremum`](lean/Energy/Increment/MomentGap.lean#L69) · [`Increment.Grid.mean_bound`](lean/Energy/Increment/MomentGap.lean#L91)

<a id="r9-3"></a>

### Lemma 9.3 · Lattice correction

[`lem:normal`](paper/main.tex#L2230) · [Audit](lean/Audit/Main.lean#L803)

`nb` is specified by the first-trial recursion. `nb_formula` proves the binomial expression. The mass ratio gives a second-order difference equation at strict lattice cuts. `pulse_step` and `principle` compare both signs against the rational function $1/(6+z^2)$. `clock_round` uses the normal expansion at the rounded position. `lattice_tail` gives the strict tail at the unrounded position by specializing `cell_expansion` at depth zero. The lattice step in centered coordinates is $3/2$.

[`Increment.nb_formula`](lean/Energy/Increment/Clock.lean#L162) · [`Increment.nb_ratio`](lean/Energy/Increment/Clock.lean#L185) · [`Increment.total`](lean/Energy/Increment/Clock.lean#L127) · [`Increment.average`](lean/Energy/Increment/Clock.lean#L137) · [`Increment.second`](lean/Energy/Increment/Clock.lean#L148) · [`Increment.point_mean`](lean/Energy/Increment/Clock.lean#L216) · [`Increment.point_second`](lean/Energy/Increment/Clock.lean#L221) · [`Increment.Grid.taylor`](lean/Energy/Increment/ShiftJet.lean#L69) · [`Increment.Grid.numerator`](lean/Energy/Increment/GridError.lean#L26) · [`Increment.Grid.pulse_step`](lean/Energy/Increment/GridError.lean#L44) · [`Increment.Grid.cancellation`](lean/Energy/Increment/GridError.lean#L75) · [`Increment.Grid.residual`](lean/Energy/Increment/GridError.lean#L98) · [`Increment.Grid.rec_coeff`](lean/Energy/Increment/Grid.lean#L35) · [`Increment.Grid.rec_zero`](lean/Energy/Increment/Grid.lean#L42) · [`Increment.Grid.principle`](lean/Energy/Increment/Grid.lean#L47) · [`Increment.Grid.endpoint`](lean/Energy/Increment/Grid.lean#L71) · [`Increment.Grid.lattice`](lean/Energy/Increment/Grid.lean#L133) · [`Increment.Grid.clock_eq`](lean/Energy/Increment/Phase.lean#L44) · [`Increment.Grid.clock_cell`](lean/Energy/Increment/Phase.lean#L54) · [`Increment.Grid.clock_above`](lean/Energy/Increment/Phase.lean#L66) · [`Increment.Grid.round`](lean/Energy/Increment/Phase.lean#L73) · [`Increment.Grid.clock_round`](lean/Energy/Increment/Phase.lean#L95) · [`Increment.Grid.unit_two`](lean/Energy/Increment/Predict.lean#L30) · [`Increment.Grid.lattice_tail`](lean/Energy/Increment/Lattice.lean#L15)

<a id="r9-4"></a>

### Lemma 9.4 · Comparison at level k

[`lem:restart`](paper/main.tex#L2301) · [Audit](lean/Audit/Main.lean#L854)

`mixed p k n` uses the original log scale with $m=n+k$. `center_mixed` passes to the threshold $\mu m+\sigma x$. `Bracket` uses two one-sided translates and includes atoms at the cut. In `cost` the comparison error is $C/m+\sqrt m\,e'_k$ and the same sequence works for both signs and all extra depths.

[`Increment.kernel_rec`](lean/Energy/Increment/Kernel.lean#L40) · [`Increment.full_comparison`](lean/Energy/Increment/Kernel.lean#L61) · [`Increment.Grid.height_wave`](lean/Energy/Increment/CutMetric.lean#L28) · [`Increment.Grid.height_tilt`](lean/Energy/Increment/CutMetric.lean#L42) · [`Increment.Grid.mixed_zero`](lean/Energy/Increment/Restart.lean#L23) · [`Increment.Grid.mixed_exact`](lean/Energy/Increment/Restart.lean#L29) · [`Increment.Grid.slopeCut_between`](lean/Energy/Increment/Restart.lean#L42) · [`Increment.Grid.slopeCut_control`](lean/Energy/Increment/Restart.lean#L58) · [`Increment.Grid.smear_step`](lean/Energy/Increment/Restart.lean#L78) · [`Increment.Grid.accumulate`](lean/Energy/Increment/Restart.lean#L93) · [`Increment.Grid.restart`](lean/Energy/Increment/Restart.lean#L118) · [`Increment.Grid.bracket_dist`](lean/Energy/Increment/CutMetric.lean#L95) · [`Increment.Grid.cost`](lean/Energy/Increment/CutMetric.lean#L114) · [`Increment.Grid.center_mixed`](lean/Energy/Increment/Discrepancy.lean#L29)
