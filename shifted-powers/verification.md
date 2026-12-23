# Verification index

**First Descent from Shifted Powers under the Collatz Map**

[Paper](paper/main.pdf) · [Source](paper/main.tex) · [Build instructions](README.md) · [Lean entry point](lean/Collatz.lean)

The index covers all **66 numbered mathematical statements**. An entry may use several formal declarations, and a declaration may appear in more than one entry. The links give the statement in the paper and the corresponding definitions, lemmas and theorems in the Lean sources. All names are fully qualified.

| Result | Start here |
| --- | --- |
| I. Survival, endpoints and recovery | [1.1](#r1-1), [3.18](#r3-18), [7.5](#r7-5) |
| II. Joint asymptotics and conditional laws | [4.6](#r4-6), [5.5](#r5-5), [6.2](#r6-2) |
| III. The polynomial criterion | [8.1](#r8-1), [8.2](#r8-2), [8.4](#r8-4) |
| Jumps, subsequential limits and empirical distributions | [6.3](#r6-3), [6.4](#r6-4), [6.5](#r6-5) |
| Abel limits, natural boundary and sharp Hölder exponent | [6.6](#r6-6), [6.7](#r6-7), [6.8](#r6-8) |
| Conditional probability series | [6.9](#r6-9) |
| Transfer to the second shift and polynomial starts | [7.6](#r7-6), [8.7](#r8-7) |
| Exact survival for odd $d$ and $m^d-2$ | [7.7](#r7-7) |
| Polynomial moments and the three cubics | [8.3](#r8-3), [8.5](#r8-5), [8.6](#r8-6) |

<a id="scope"></a>

## Scope and hypotheses

The formal proofs use Lean 4.36.0 and Mathlib v4.36.0. Every numbered result has a proof in the project, sometimes via equivalent statements or a different argument. No mathematical lemma is being imported as an unverified hypothesis. The following restrictions are part of the mathematical statements.

- **Time and sampling.** The shortcut [`Collatz.T`](lean/Collatz/Basic/Shortcut.lean#L20) is iterated on nonnegative integers. [`Collatz.Powers.block`](lean/Collatz/Powers/Shells.lean#L23) ranges over $2^t\le m<2^{t+1}$. The formal first descent time [`Collatz.Passage.first`](lean/Collatz/Passage.lean#L30) is an extended natural number. [`Collatz.Passage.after`](lean/Collatz/Passage.lean#L33) identifies $\sigma(y)>t$ with [`Collatz.Powers.Survives`](lean/Collatz/Powers/Descent.lean#L20), which uses weak comparison through every positive time up to $t$. Zero has infinite first descent time and never passes the strict endpoint test. For both shifts at positive horizons and for general polynomial starts on sufficiently large blocks, the affine bound excludes ties. The strict endpoint test is separate. [`Collatz.Passage.givenTerminal`](lean/Collatz/Passage.lean#L65) takes the intersection before division. [`Collatz.Passage.denominators`](lean/Collatz/Passage.lean#L148) proves positivity at every $t\ge1$ for both shifts.
- **Integer cells.** [`Collatz.Sampling.cell`](lean/Collatz/Sampling.lean#L25) uses the actual filtered block, the exponent of two in $m$ and the integer odd count. Natural subtraction in [`Collatz.Sampling.values`](lean/Collatz/Sampling.lean#L23) loses no information on a selected cell because its count is at least $b_t$. In particular the input $2^t$ contributes to its own valuation $t$, even when other inputs have the same parity word.
- **Asymptotics.** The degree is fixed. [`Collatz.Rates.SameOrder`](lean/Collatz/Rates/Order.lean#L22) requires eventual upper and lower bounds by positive multiples of an eventually positive function. The upper margin below one in Theorem 1.1 is an additional inequality. In the profile formulas a sum of absolute errors tends to zero over the full discrete domain. [`Collatz.SquareProfile.gap`](lean/Collatz/SquareProfile/Normalize.lean#L25) is the $\ell^1$ distance, twice the total variation distance of probability mass functions. [`Collatz.HigherProfile.normal`](lean/Collatz/HigherProfile/Marginal.lean#L48) uses bounded continuous tests against the standard Gaussian density. Total variation in higher degrees compares two discrete distributions.
- **Moving boundaries.** The strict renewal function [`Collatz.Bridge.Line.U`](lean/Collatz/Bridge/Levels.lean#L79) excludes its upper endpoint. [`Collatz.Bridge.Line.Compatible`](lean/Collatz/Bridge/Lattice.lean#L32) imposes the changing lattice at each length. The negative direction uses [`Collatz.Bridge.Line.flip`](lean/Collatz/Bridge/Line.lean#L47). The finite avoidance limit [`Collatz.Reversal.psi`](lean/Collatz/Reversal/Supremum.lean#L17) is identified with the probability of a **strict** inequality for the maximum on [`Collatz.Oscillation.iid`](lean/Collatz/Oscillation/Walk.lean#L34), including at atoms. The maximum is attained at a unique time almost surely.
- **Oscillations.** [`Collatz.Oscillation.scaled`](lean/Collatz/Oscillation/Sequences.lean#L24) is scaled survival. [`Collatz.Oscillation.ratio`](lean/Collatz/Oscillation/Sequences.lean#L26) is the conditional ratio multiplied by $t$ for squares alone. The covering numbers, box dimensions and singular continuous limits are for this latter sequence. [`Collatz.Oscillation.number`](lean/Collatz/Oscillation/Covers.lean#L25) uses covers by closed intervals of length $\epsilon$. The phase at index $i$ in [`Collatz.Oscillation.tau`](lean/Collatz/Oscillation/Curve.lean#L86) is $u_{i+1}$. The jump formula itself uses the original positive time $n$. The empirical measure [`Collatz.Oscillation.empirical`](lean/Collatz/Oscillation/Empirical.lean#L34) at index $N$ includes times 1 through $N+1$.
- **Series and radii.** [`Collatz.Boundary.generating`](lean/Collatz/Boundary/Series.lean#L20) sums $P_d(t)z^t$ from $t=1$. This is [`Collatz.Boundary.gf`](lean/Collatz/Boundary/Circle.lean#L17) applied to [`Collatz.Powers.survival`](lean/Collatz/Powers/Probability.lean#L32) at d. The fair-word series [`Collatz.Boundary.fairSeries`](lean/Collatz/Boundary/Renewal.lean#L105) starts at zero. For `Circle`, the three clauses are interior absolute convergence and analyticity, exterior failure of absolute convergence, and absence of a matching analytic germ at every boundary point. Over $\mathbb C$, `Converges` uses unconditional `Summable`. A failure of this property alone would leave open convergence of ordinary ordered partial sums. [`Collatz.Boundary.Circle.not_ordered_outside`](lean/Collatz/Boundary/Convergence.lean#L58) proves exterior divergence in the ordinary order for any nonnegative radius satisfying [`Collatz.Boundary.Circle`](lean/Collatz/Boundary/Circle.lean#L22). The square series converges even on the closed disk by [`Collatz.Boundary.RegularSize.closed`](lean/Collatz/Boundary/Square.lean#L56) and [`Collatz.Boundary.RegularSize.uniform`](lean/Collatz/Boundary/Rays.lean#L108). For $d\ge3$, [`Collatz.Boundary.summable_iff`](lean/Collatz/Boundary/Series.lean#L22) gives the exact absolute convergence domain. [`Collatz.Boundary.not_ordered_on_or_outside`](lean/Collatz/Boundary/Convergence.lean#L40) rules out every ordinary limit on and outside the circle by the lower bound from Theorem 1.1.
- **Directions and signs.** Since $\delta_t\equiv-\alpha t\bmod 1$, the positive direction $\zeta_j$ samples the character with a minus sign. The denominator in [`Collatz.Boundary.transform_eq`](lean/Collatz/Boundary/Fourier.lean#L33) is $-(\log Z-2\pi i j)$. The calculation at $j\ge0$ extends to $j\in\mathbb Z$ by [`Collatz.Boundary.phaseCoeff_neg`](lean/Collatz/Boundary/IntegerRays.lean#L36) and [`Collatz.Boundary.orbit_negative`](lean/Collatz/Boundary/Rays.lean#L26). The integer-indexed formula, order bounds and radial limits are linked in [6.7](#r6-7) and [6.9](#r6-9). [`Collatz.Boundary.OffOrbit`](lean/Collatz/Boundary/Spectrum.lean#L68) excludes every integer power, including negative ones. A zero scaled limit in a direction does not imply analytic continuation there.
- **Conditioning.** [`Collatz.Boundary.gf`](lean/Collatz/Boundary/Circle.lean#L17) applied to [`Collatz.Rates.conditional`](lean/Collatz/Rates/Main.lean#L27) uses $P_d/H_d$ itself. Multiplication by t in degree two belongs to the phase average only. The logarithm enters via [`Collatz.Boundary.log_abel`](lean/Collatz/Boundary/Weighted.lean#L104). No such multiplier occurs in the higher-degree calculation.
- **Transfer.** [`Collatz.Boundary.Tracks`](lean/Collatz/Boundary/Transfer.lean#L21) requires $K>0$ and $a_t/P_2(t)\to K$. The supremum in Corollary 7.6 is expressed by [`Collatz.Boundary.Tracks.uniform`](lean/Collatz/Boundary/Transfer.lean#L90) with one radial threshold for all unit directions. [`Collatz.Boundary.strict_tracks`](lean/Collatz/Boundary/Transfer.lean#L154) keeps the strict inequality at every admissible critical image. Equality in the rate comparison supplies no ratio hypothesis.
- **Polynomial starts.** [`Collatz.Local.Starts`](lean/Collatz/Local/Integer.lean#L19) requires exactly $f\in\mathbb Z[X]$ of degree at least two with positive leading coefficient. [`Collatz.Passage.input`](lean/Collatz/Passage.lean#L103) converts nonpositive starts to zero, using the same convention as the paper for the first few coefficients. By [`Collatz.Local.Starts.large`](lean/Collatz/Local/Integer.lean#L57) the conversion is exact on all sufficiently large blocks. [`Collatz.Local.Starts.transfer`](lean/Collatz/Local/Integer.lean#L105) identifies the integer events with residue averages for all sufficiently large $t$. [`Collatz.Local.Starts.haar`](lean/Collatz/Local/Haar.lean#L123) relates these to normalized Haar measure on $\mathbb Z_2$ in the same eventual range. For the raw $2$-adic image, [`Collatz.Local.polynomial_haar`](lean/Collatz/Local/Haar.lean#L116) holds at every horizon. Clipping the integer values can change early parities. For $f(X)=X^2-4$ at $t=1$, $P_f=1$ and $H_f=1/2$. A ratio represents conditional survival only when the events are nested and the denominator is positive. On each chart, [`Collatz.Local.Zoom.pushforward`](lean/Collatz/Local/Pushforward.lean#L65) identifies the output law as an equality of Borel probability measures, using [`Collatz.Local.uniformBall`](lean/Collatz/Local/Pushforward.lean#L50) for normalized Haar measure on a ball. The local statements also work with coefficients in $\mathbb Z_2$. Distinct critical parameters may have the same image.
- **Frequency assumption.** With an admissible regular parameter, Theorem 8.1 requires [`Collatz.Local.Frequencies`](lean/Collatz/Polynomial/Frequency.lean#L21) only on [`Collatz.Local.active`](lean/Collatz/Local/Series.lean#L75). This means $s_n(f(a))/n\to\beta_a$ at admissible critical images. The rest of the frequency function is unconstrained. The criterion uses a strict inequality. If equality occurs and there is no improving point, the rate is $I_2$ with no assertion of a ratio limit at that boundary. Strict reverse inequalities at every active point give a finite positive ratio limit. Neither branch without an admissible regular parameter assumes frequencies. Proposition 8.3 requires the frequencies at **all** critical images and $z>0$. Corollary 8.5 assumes only quadratic local degree at every critical point, which allows the critical set to be empty.
- **Optimization and constants.** The closed interval used in [`Collatz.CriticalRate.values`](lean/Collatz/CriticalRate/Cost.lean#L24) includes the all-prefix case. [`Collatz.Local.optimum`](lean/Collatz/Polynomial/Frequency.lean#L100) exhibits the minimum over the regular rate and the critical costs. The optimizer statements in [8.4](#r8-4) justify the inner minima. [`Collatz.Local.partition_exists`](lean/Collatz/Polynomial/Constants.lean#L33) supplies the partition argument to the explicit series formulas, so the existence of a partition is proved. [`Collatz.Local.Partition.Converges`](lean/Collatz/Polynomial/Constants.lean#L159) and [`Collatz.Local.Partition.constant`](lean/Collatz/Polynomial/Constants.lean#L157) describe convergence and the value of the series.

The comparison with Breuer and Simon in §6 uses their external right-limit criterion. It is outside the formalization. Every numbered boundary result is proved directly, without that criterion. The project also leaves the general existence of critical-image frequencies open.

### Notation

| Paper | Lean |
| --- | --- |
| $\alpha,\ b_t,\ \delta_t$ | [`Collatz.Rates.slope`](lean/Collatz/Rates/Slope.lean#L23), [`Collatz.Rates.bar`](lean/Collatz/Rates/Slope.lean#L45), [`Collatz.SquareProfile.phase`](lean/Collatz/SquareProfile/Weighted.lean#L41) |
| $q_d,\ I_d,\ D(u,q)$ | [`Collatz.Rates.qd`](lean/Collatz/Rates/Slope.lean#L64), [`Collatz.Rates.rate`](lean/Collatz/Rates/Tilt.lean#L71), [`Collatz.Rates.score`](lean/Collatz/Rates/Tilt.lean#L68) |
| $B,\ Z,\ \rho,\ C_d(q),\ \mathcal S_t$ | [`Collatz.Rates.B`](lean/Collatz/Rates/Tilt.lean#L29), [`Collatz.Rates.Z`](lean/Collatz/Rates/Tilt.lean#L32), [`Collatz.Rates.rho`](lean/Collatz/Rates/Tilt.lean#L34), [`Collatz.Rates.cost`](lean/Collatz/Rates/Measure.lean#L21), [`Collatz.Rates.scale`](lean/Collatz/Rates/Tilt.lean#L36) |
| $P_d(t),H_d(t),P_d(t)/H_d(t)$ | [`Collatz.Powers.survival`](lean/Collatz/Powers/Probability.lean#L32), [`Collatz.Powers.endpoint`](lean/Collatz/Powers/Probability.lean#L34), [`Collatz.Rates.conditional`](lean/Collatz/Rates/Main.lean#L27) |
| $P_d^{[-2]}(t),H_d^{[-2]}(t)$ | [`Collatz.FixedPrefix.surviveTwo`](lean/Collatz/FixedPrefix/Odds.lean#L19), [`Collatz.FixedPrefix.endTwo`](lean/Collatz/FixedPrefix/Odds.lean#L21) |
| $\mathcal M_{U,t}(k,h)$ | [`Collatz.SquareProfile.joint`](lean/Collatz/SquareProfile/Joint.lean#L22), [`Collatz.HigherProfile.raw`](lean/Collatz/HigherProfile/Input.lean#L19), [`Collatz.Sampling.raw_cell`](lean/Collatz/Sampling.lean#L41) |
| $\lambda_d,\ \sigma_d,\ G_t$ | [`Collatz.Fluctuations.center`](lean/Collatz/Fluctuations/Parameters.lean#L18), [`Collatz.Fluctuations.spread`](lean/Collatz/Fluctuations/Parameters.lean#L20), [`Collatz.Fluctuations.massGrid`](lean/Collatz/Fluctuations/Parameters.lean#L22) |
| $F_d,\ \mathcal F_d,\ \mu_d,\ \mathcal K_d$ | [`Collatz.Oscillation.curve`](lean/Collatz/Oscillation/Curve.lean#L92), [`Collatz.Oscillation.profile`](lean/Collatz/Oscillation/Curve.lean#L94), [`Collatz.Oscillation.atoms`](lean/Collatz/Oscillation/Atoms.lean#L27), [`Collatz.Oscillation.limits`](lean/Collatz/Oscillation/Limits.lean#L22) |
| $\mathcal P_d,\ \zeta_j,\ \mathcal R_d\zeta_j,\ \widehat{\mathcal F}_d(j)$ | [`Collatz.Boundary.generating`](lean/Collatz/Boundary/Series.lean#L20), [`Collatz.Boundary.direction`](lean/Collatz/Boundary/Characters.lean#L20), [`Collatz.Boundary.point`](lean/Collatz/Boundary/Fourier.lean#L17), [`Collatz.Boundary.transform`](lean/Collatz/Boundary/Fourier.lean#L22) |
| $\pi_t,\ \Pi,\ C_{d,j}$ | [`Collatz.Oscillation.positiveMass`](lean/Collatz/Oscillation/Peak.lean#L142) at bias $1/2$, [`Collatz.Boundary.fairSeries`](lean/Collatz/Boundary/Renewal.lean#L105), [`Collatz.Boundary.transform`](lean/Collatz/Boundary/Fourier.lean#L22) |
| $\mathcal Q_d,\ m_d,\ \widehat F_d(j)$ | [`Collatz.Boundary.gf`](lean/Collatz/Boundary/Circle.lean#L17) applied to [`Collatz.Rates.conditional`](lean/Collatz/Rates/Main.lean#L27), [`Collatz.Boundary.clock`](lean/Collatz/Boundary/Conditional.lean#L78), [`Collatz.Boundary.curveCoeff`](lean/Collatz/Boundary/ConditionalFourier.lean#L17) |
| $\nu_a,\ \kappa_a,\ \Theta,\ \Phi_a$ | [`Collatz.Local.mult`](lean/Collatz/Local/Charts.lean#L73), [`Collatz.Local.kappa`](lean/Collatz/Polynomial/Frequency.lean#L24), [`Collatz.CriticalRate.threshold`](lean/Collatz/CriticalRate/Score.lean#L23), [`Collatz.CriticalRate.costAt`](lean/Collatz/CriticalRate/Cost.lean#L21) |
| $q,\ \Lambda_d,\ \chi_d,\ W_d$ in §6 | [`Collatz.Oscillation.bias`](lean/Collatz/Oscillation/Curve.lean#L20) · [`Collatz.Oscillation.factorL`](lean/Collatz/Oscillation/Curve.lean#L27) · [`Collatz.Oscillation.factorA`](lean/Collatz/Oscillation/Curve.lean#L24) · [`Collatz.Oscillation.cdf`](lean/Collatz/Oscillation/Curve.lean#L29) |
| $w_{d,j},\ \widehat G(j)$ for $j\in\mathbb Z$ | [`Collatz.Boundary.rayPoint`](lean/Collatz/Boundary/IntegerRays.lean#L25) · [`Collatz.Boundary.phaseCoeff`](lean/Collatz/Boundary/IntegerRays.lean#L22) |
| $Y_f,\ \log M(z),\ \mathbb E z^{s_t(Y_f)}$ | [`Collatz.Passage.input`](lean/Collatz/Passage.lean#L103) · [`Collatz.Local.fairLog`](lean/Collatz/Polynomial/Moments.lean#L33) · [`Collatz.Local.moment`](lean/Collatz/Local/Integer.lean#L123) |
| $P_f(t),H_f(t)$ | [`Collatz.Local.actual`](lean/Collatz/Local/Integer.lean#L83) with the two constructors of [`Collatz.SquareProfile.Condition`](lean/Collatz/SquareProfile/Limit.lean#L19) |

<a id="audit"></a>

## Reproducing the audit

From the article directory, with the dependencies available, run the following commands.

~~~sh
cd lean
lake build
lake env lean Audit/Main.lean
lake env lean Audit/Statements.lean
lake env lean Audit/Closure.lean
~~~

- [Main.lean](lean/Audit/Main.lean) lists the main results and principal consequences. [Statements.lean](lean/Audit/Statements.lean) covers the other numbered items. The two files issue `#check` and `#print axioms` for **485 distinct names** including definitions and technical lemmas. Some statements use a declaration already printed for another entry.
- [Closure.lean](lean/Audit/Closure.lean) enumerates the visible declarations in the imported article modules and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. Generated declarations are included. Counts from this scan do not count mathematical results.
- After the build, run `python checks/audit.py --all` from the article directory to include all ten [subject audits](lean/Audit/). The script checks the numbers, labels, headings, declaration names and line links, runs the checks together and compares the returned names with the requested list. Repeated names across subject files are expected. Add `--show` for the actual Lean types and every dependency report.

For a fast check without Lean, run `python checks/verification_index.py` from this article directory. After editing source lines, use `python checks/verification_index.py --write` and review the changes. The [index checker](checks/verification_index.py) derives lines from the current TeX labels, audit headers and qualified Lean declarations. A changed statement, heading or numbering still calls for a manual review of the mapping.

The local build and individual audits succeeded. The two paper audits and ten subject audits returned **1,135 reports on 931 distinct names**. The closure check covered **2,818 visible declarations in 231 article modules** including the import root. Only the three standard axioms listed above occurred. No proof placeholders, custom axioms or native evaluation axioms were used.

The local build reused installed caches for the nine external dependencies at the locked revisions. A fresh network installation was not tested.

The audit checks the compiled declarations. Matching their meaning to the English statements still requires reading the definitions and hypotheses. The Python computations, references, attribution and English prose are outside Lean.

<a id="proof-differences"></a>

## Differences between the written and formal proofs

The equivalence to check in each entry is the meaning of the statement, including its domain, quantifiers, hypotheses and normalization. A single theorem in the paper may correspond to several declarations. The paths to those conclusions can differ. The following comparisons identify where the arguments meet.

- **[Corollary 3.18](#r3-18), recovery at the lowest endpoint.** The paper moves a surviving suffix from layer $k$ to layer $k-1$ and appends $d$ ones. Its original probability changes by $2^{1-d}$. The Lean proof makes the same injection in the tilted suffix law. The multiplier is $q_d^d$ in [`Collatz.Rates.lowest_lower`](lean/Collatz/Rates/Recovery.lean#L105). The identity $q_d^d=2^{1-d}$ in [`Collatz.Rates.lowest_recovery`](lean/Collatz/Rates/Recovery.lean#L135) restores the stated constant. Both keep the terminal count exactly $b_t$.
- **[Proposition 6.3](#r6-3), the maximum.** The paper splits an infinite walk at its almost surely unique maximum. In Lean, [`Collatz.Oscillation.peak_split`](lean/Collatz/Oscillation/Peak.lean#L119) first splits finite words. Summation and passage to the limit give [`Collatz.Oscillation.psi_series`](lean/Collatz/Oscillation/Peak.lean#L216). The infinite product model then gives [`Collatz.Oscillation.maximum_law`](lean/Collatz/Oscillation/Maximum.lean#L116). Both include time zero and use a strict upper cutoff, even at atoms.
- **[Theorem 6.7](#r6-7), all degrees and directions.** The paper unfolds the integral over successive unit intervals and integrates against the measure in Proposition 6.3. The formal proof expands [`Collatz.Oscillation.profile_series`](lean/Collatz/Oscillation/Mean.lean#L86) by word length. The switch in [`Collatz.Boundary.wave_transform`](lean/Collatz/Boundary/Characters.lean#L81) implements the strict endpoint. Both arguments use the finite weighted mass [`Collatz.Oscillation.integral_atoms`](lean/Collatz/Oscillation/Atoms.lean#L146), including in degree two. Time zero uses phase 1 in the code and supplies the constant term of the fair series. For the other directions, [`Collatz.Boundary.trig_dense`](lean/Collatz/Boundary/Spectrum.lean#L23) uses the density of Fourier monomials in the circle's $L^1$ space directly.
- **[Corollary 6.8](#r6-8), boundary regularity.** The text integrates the radial derivative. [`Collatz.Boundary.radial_project`](lean/Collatz/Boundary/Cusp.lean#L26) applies the real one-sided l'Hôpital rule to each projection of the difference quotient. For the Hölder bound the text splits the coefficient sum at the inverse distance. [`Collatz.Boundary.power_difference`](lean/Collatz/Boundary/Holder.lean#L20) instead bounds each difference of powers by a multiple of a positive radial difference. [`Collatz.Boundary.holder_of_cusp`](lean/Collatz/Boundary/Holder.lean#L76) then uses the limit on the positive radius. Both approaches yield the same two-point estimate, including the endpoints.
- **[Corollaries 6.9](#r6-9) and [7.6](#r7-6), normalizations.** The conditional transform in the code is multiplied by the negative frequency, reversing the sign of the display in the text. For the transfer estimate, Lean first bounds the difference $z(A'(z)-K\mathcal P_2'(z))$ by an absolutely convergent error series. Division is safe uniformly for $r>1/2$. The limits for negative indices are obtained by conjugation.
- **[Theorem 8.1](#r8-1) and [Lemma 8.2](#r8-2), parameter balls.** The paper uses normalized Haar measure on each ball. Lean first relates actual integer sampling to complete residue classes in [`Collatz.Local.Starts.transfer`](lean/Collatz/Local/Integer.lean#L105) and proves the Borel measure identity [`Collatz.Local.Zoom.pushforward`](lean/Collatz/Local/Pushforward.lean#L65) from the cylinder probabilities. This supplies the uniform suffix law on each chart.
- **[Theorem 8.1](#r8-1), the improving lower bound.** The paper takes the optimizing fraction $\lambda_*$, fixes the lowest allowed endpoint and counts rotations that stay above a chord. For any exponent strictly above the optimum, [`Collatz.Local.slack`](lean/Collatz/Polynomial/Lower.lean#L18) chooses a slightly larger fraction $y$ and a band $q-\delta$ to $q+\delta$. The lower edge still clears the barrier. Concentration and rotations of reversed suffixes give [`Collatz.Local.viable_lower`](lean/Collatz/Polynomial/Suffix.lean#L94), used by [`Collatz.Local.Charts.advantage`](lean/Collatz/Polynomial/Lower.lean#L78). Taking the exponent down to the optimum gives the same rate. This part of the theorem asserts an exponential rate only. The ratio under the strict reverse inequalities has its own proof in [`Collatz.Local.strict_ratio`](lean/Collatz/Polynomial/Ratios.lean#L173).

## Statement index

[§1](#sec1) · [§2](#sec2) · [§3](#sec3) · [§4](#sec4) · [§5](#sec5) · [§6](#sec6) · [§7](#sec7) · [§8](#sec8)

<a id="sec1"></a>

## 1. Introduction

<a id="r1-1"></a>

### Theorem 1.1 · Main Theorem I, survival and recovery

[`thm:rates`](paper/main.tex#L131) · [Audit](lean/Audit/Main.lean#L12)

Both probabilities are fractions of the integer block. The introduction table conditions by intersecting events and proves both margins for the first shift in higher degrees. Both denominators are positive for every positive horizon. The last entry certifies the decimal enclosure of the cubic gap.

- [`Collatz.Passage.after`](lean/Collatz/Passage.lean#L33) · [`Collatz.Passage.clock`](lean/Collatz/Passage.lean#L48) · [`Collatz.Passage.first_shift`](lean/Collatz/Passage.lean#L77)
- [`Collatz.Passage.first_condition`](lean/Collatz/Passage.lean#L87) · [`Collatz.Passage.denominators`](lean/Collatz/Passage.lean#L148) · [`Collatz.Passage.introduction`](lean/Collatz/Passage.lean#L180)
- [`Collatz.Rates.square_survival`](lean/Collatz/Rates/Main.lean#L33) · [`Collatz.Rates.square_endpoint`](lean/Collatz/Rates/Main.lean#L43) · [`Collatz.Rates.square_conditional`](lean/Collatz/Rates/Main.lean#L53)
- [`Collatz.Rates.higher_survival`](lean/Collatz/Rates/Main.lean#L74) · [`Collatz.Rates.higher_endpoint`](lean/Collatz/Rates/Main.lean#L78)
- [`Collatz.Rates.gap`](lean/Collatz/Rates/Tilt.lean#L140)
- [`Collatz.Rates.entropy_gap`](lean/Collatz/Rates/Main.lean#L88)
- [`Collatz.Rates.higher_separation`](lean/Collatz/Rates/Recovery.lean#L162)
- [`Collatz.Rates.conditional_counts`](lean/Collatz/Rates/Main.lean#L29)
- [`Collatz.Rates.numerical_transition`](lean/Collatz/Rates/Cube.lean#L37) · [`Collatz.Rates.cube_gap`](lean/Collatz/Rates/Cube.lean#L108)

- [`Collatz.Passage.first_zero`](lean/Collatz/Boundary/Convergence.lean#L19) · [`Collatz.Passage.at_zero`](lean/Collatz/Boundary/Convergence.lean#L22)

<a id="sec2"></a>

## 2. Parity Words and Arithmetic Sampling

<a id="r2-1"></a>

### Theorem 2.1 · Finite parity law

[`thm:law`](paper/main.tex#L379) · [Audit](lean/Audit/Statements.lean#L11)

Applies to every natural-valued statistic for positive degree, including length zero and shortened prefixes.

- [`Collatz.Powers.word_distribution`](lean/Collatz/Powers/Shells.lean#L116) · [`Collatz.Powers.contribution`](lean/Collatz/Powers/Shells.lean#L67) · [`Collatz.Powers.cutoff`](lean/Collatz/Powers/Shells.lean#L108)
- [`Collatz.Powers.cutoff_iff`](lean/Collatz/Powers/Shells.lean#L113)

<a id="r2-2"></a>

### Lemma 2.2 · The affine offset

[`lem:offset`](paper/main.tex#L408) · [Audit](lean/Audit/Statements.lean#L21)

The sign comparison requires a positive prefix and a start greater than the full offset bound.

- [`Collatz.affine`](lean/Collatz/Basic/Affine.lean#L33) · [`Collatz.offset_bound`](lean/Collatz/Basic/Affine.lean#L45) · [`Collatz.sign_test`](lean/Collatz/Basic/Affine.lean#L71)

<a id="r2-3"></a>

### Corollary 2.3 · The two events

[`cor:actual`](paper/main.tex#L427) · [Audit](lean/Audit/Statements.lean#L29)

The two tests are exact on the whole block for the first shift, and eventually for the integer polynomials in §8.

- [`Collatz.Powers.shifted_sign`](lean/Collatz/Powers/Descent.lean#L38) · [`Collatz.Powers.actual_survival`](lean/Collatz/Powers/Descent.lean#L47) · [`Collatz.Powers.actual_endpoint`](lean/Collatz/Powers/Descent.lean#L56)
- [`Collatz.Powers.Safe.high`](lean/Collatz/Powers/Descent.lean#L60)
- [`Collatz.Local.Starts.growth`](lean/Collatz/Local/Integer.lean#L38) · [`Collatz.Local.Starts.large`](lean/Collatz/Local/Integer.lean#L57) · [`Collatz.Local.Starts.transfer`](lean/Collatz/Local/Integer.lean#L105)

<a id="r2-4"></a>

### Lemma 2.4 · Parity correspondence

[`lem:parity`](paper/main.tex#L453) · [Audit](lean/Audit/Statements.lean#L43)

The finite bijections give fair suffixes. The 2-adic shortcut has the stated branches and its parity stream is bijective.

- [`Collatz.bits_iff`](lean/Collatz/Basic/Parity.lean#L60) · [`Collatz.parity_bijective`](lean/Collatz/Basic/Parity.lean#L83)
- [`Collatz.Local.word_iff`](lean/Collatz/Local/Words.lean#L27)
- [`Collatz.Local.twice_step`](lean/Collatz/Local/Dynamics.lean#L28) · [`Collatz.Local.step_nat`](lean/Collatz/Local/Dynamics.lean#L34) · [`Collatz.Local.parity_prefix`](lean/Collatz/Local/Dynamics.lean#L79)
- [`Collatz.Local.parity_infinite`](lean/Collatz/Local/Dynamics.lean#L85) · [`Collatz.Local.parity_shift`](lean/Collatz/Local/Dynamics.lean#L110)
- [`Collatz.Local.tails_bijective`](lean/Collatz/Local/Words.lean#L84) · [`Collatz.Local.suffix_sum`](lean/Collatz/Local/Words.lean#L92)

<a id="r2-5"></a>

### Lemma 2.5 · Precision on one progression

[`lem:power`](paper/main.tex#L483) · [Audit](lean/Audit/Statements.lean#L65)

The input class has depth one in odd degree and two in even degree. Multiplication by an odd element preserves precision.

- [`Collatz.Powers.forced_divisibility`](lean/Collatz/Powers/Units.lean#L48) · [`Collatz.Powers.afterZeros_exact`](lean/Collatz/Powers/Units.lean#L89) · [`Collatz.Powers.afterZeros_iff`](lean/Collatz/Powers/Units.lean#L95)
- [`Collatz.Powers.progression_precision`](lean/Collatz/Powers/Units.lean#L114)

<a id="r2-6"></a>

### Lemma 2.6 · The forced prefix

[`lem:prefix`](paper/main.tex#L511) · [Audit](lean/Audit/Statements.lean#L75)

Odd and even runs, joined state and truncated word, including an empty suffix.

- [`Collatz.Powers.after_ones`](lean/Collatz/Powers/Prefix.lean#L62) · [`Collatz.Powers.shell_odd`](lean/Collatz/Powers/Prefix.lean#L57) · [`Collatz.Powers.shell_even`](lean/Collatz/Powers/Prefix.lean#L70)
- [`Collatz.Powers.after_prefix`](lean/Collatz/Powers/Prefix.lean#L76) · [`Collatz.Powers.shell_word`](lean/Collatz/Powers/Prefix.lean#L92)

<a id="r2-7"></a>

### Lemma 2.7 · Uniformity on a block of odd inputs

[`lem:uniform`](paper/main.tex#L533) · [Audit](lean/Audit/Statements.lean#L87)

The empty word is covered separately by the first disjunct in the length condition.

- [`Collatz.Powers.odd_uniform`](lean/Collatz/Powers/Uniform.lean#L66)

<a id="r2-8"></a>

### Lemma 2.8 · Partition of the parameter block

[`lem:sum`](paper/main.tex#L550) · [Audit](lean/Audit/Statements.lean#L91)

Counts parameters with their actual valuation. The left endpoint has valuation equal to the horizon.

- [`Collatz.Powers.split_block`](lean/Collatz/Powers/Shells.lean#L44) · [`Collatz.Powers.shell_sum`](lean/Collatz/Powers/Shells.lean#L82) · [`Collatz.Powers.tail_sum`](lean/Collatz/Powers/Shells.lean#L103)
- [`Collatz.SquareProfile.layer_exact`](lean/Collatz/SquareProfile/Shell.lean#L53) · [`Collatz.SquareProfile.layer_size`](lean/Collatz/SquareProfile/Shell.lean#L56)

<a id="r2-9"></a>

### Corollary 2.9 · Counts

[`cor:probability`](paper/main.tex#L581) · [Audit](lean/Audit/Statements.lean#L103)

Indicator specialization, the whole all-odd tail and the ordering of the integer counts.

- [`Collatz.Powers.event_law`](lean/Collatz/Powers/Statistics.lean#L82) · [`Collatz.Powers.pure_count`](lean/Collatz/Powers/Statistics.lean#L89) · [`Collatz.Powers.survival_event`](lean/Collatz/Powers/Statistics.lean#L104)
- [`Collatz.Powers.endpoint_event`](lean/Collatz/Powers/Statistics.lean#L112) · [`Collatz.Powers.count_bounds`](lean/Collatz/Powers/Statistics.lean#L120)

<a id="r2-10"></a>

### Corollary 2.10 · Probabilities

[`cor:probabilities`](paper/main.tex#L599) · [Audit](lean/Audit/Statements.lean#L115)

Dividing by the block size preserves the two event counts and gives a positive denominator.

- [`Collatz.Powers.probability_law`](lean/Collatz/Powers/Probability.lean#L60) · [`Collatz.Powers.survival_law`](lean/Collatz/Powers/Probability.lean#L69) · [`Collatz.Powers.endpoint_law`](lean/Collatz/Powers/Probability.lean#L76)
- [`Collatz.Powers.probability_bounds`](lean/Collatz/Powers/Probability.lean#L83) · [`Collatz.Powers.conditional_ratio`](lean/Collatz/Powers/Probability.lean#L95)

<a id="r2-11"></a>

### Proposition 2.11 · Free suffix recursion

[`prop:recursion`](paper/main.tex#L627) · [Audit](lean/Audit/Statements.lean#L127)

Arbitrary Boolean tests at all prefixes, including the initial state.

- [`Collatz.Powers.ones_fill`](lean/Collatz/Powers/Statistics.lean#L38)
- [`Collatz.Powers.paths_count`](lean/Collatz/Powers/Paths.lean#L68) · [`Collatz.Powers.branch_count`](lean/Collatz/Powers/Paths.lean#L119)

<a id="r2-12"></a>

### Corollary 2.12 · Computing both numerators

[`cor:tally`](paper/main.tex#L644) · [Audit](lean/Audit/Statements.lean#L135)

The two choices of test have the same terminal contribution.

- [`Collatz.Powers.valid_safe`](lean/Collatz/Powers/Counts.lean#L31) · [`Collatz.Powers.valid_high`](lean/Collatz/Powers/Counts.lean#L41) · [`Collatz.Powers.compute_survival`](lean/Collatz/Powers/Counts.lean#L69)
- [`Collatz.Powers.compute_endpoint`](lean/Collatz/Powers/Counts.lean#L74)

<a id="r2-13"></a>

### Proposition 2.13 · A finite sample

[`prop:sample`](paper/main.tex#L656) · [Audit](lean/Audit/Statements.lean#L145)

All six counts, the denominator and both square arrays of layer contributions are checked by kernel evaluation of the proved recursion.

- [`Collatz.Powers.block_card`](lean/Collatz/Powers/Shells.lean#L25)
- [`Collatz.Powers.sample_fourteen`](lean/Collatz/Powers/Counts.lean#L91)
- [`Collatz.Powers.contributions_sum`](lean/Collatz/Powers/Samples.lean#L14) · [`Collatz.Powers.square_contributions`](lean/Collatz/Powers/Samples.lean#L25)

<a id="sec3"></a>

## 3. The Square–Cube Transition

<a id="r3-1"></a>

### Lemma 3.1 · Two choices of bias

[`lem:tilt`](paper/main.tex#L717) · [Audit](lean/Audit/Statements.lean#L155)

The square and higher-degree tilts are distinct. The comparison uses the exact entropy identity.

- [`Collatz.Rates.scale_bounds`](lean/Collatz/Rates/Tilt.lean#L97) · [`Collatz.Rates.J_square`](lean/Collatz/Rates/Tilt.lean#L83) · [`Collatz.Rates.J_higher`](lean/Collatz/Rates/Tilt.lean#L86)
- [`Collatz.Rates.geometric_square`](lean/Collatz/Rates/Tilt.lean#L55) · [`Collatz.Rates.flat_higher`](lean/Collatz/Rates/Tilt.lean#L60)
- [`Collatz.Rates.qd_lt_slope`](lean/Collatz/Rates/Slope.lean#L80)
- [`Collatz.Rates.gap`](lean/Collatz/Rates/Tilt.lean#L140)
- [`Collatz.Rates.entropy_gap`](lean/Collatz/Rates/Main.lean#L88)

<a id="r3-2"></a>

### Lemma 3.2 · Cutoff

[`lem:cut`](paper/main.tex#L767) · [Audit](lean/Audit/Statements.lean#L169)

For any word event, omitting layers from the cutoff onward costs at most the stated geometric tail.

- [`Collatz.Rates.truncated`](lean/Collatz/Rates/Layers.lean#L57) · [`Collatz.Rates.stop_le`](lean/Collatz/Rates/Layers.lean#L28) · [`Collatz.Rates.omitted_scale`](lean/Collatz/Rates/Layers.lean#L103)

<a id="r3-3"></a>

### Lemma 3.3 · Layer identity

[`lem:measure`](paper/main.tex#L791) · [Audit](lean/Audit/Statements.lean#L177)

Event contained in the high endpoint event. The tilt is applied only after the forced part.

- [`Collatz.Rates.measure_change`](lean/Collatz/Rates/Measure.lean#L99) · [`Collatz.Rates.tilted_word`](lean/Collatz/Rates/Measure.lean#L46) · [`Collatz.Rates.part_sum`](lean/Collatz/Rates/Measure.lean#L74)

<a id="r3-4"></a>

### Lemma 3.4 · The join

[`lem:join`](paper/main.tex#L806) · [Audit](lean/Audit/Statements.lean#L185)

Complete prefix with a suffix of the indicated length. Both sufficient conditions are proved.

- [`Collatz.Rates.finish_pos`](lean/Collatz/Rates/Suffix.lean#L26) · [`Collatz.Rates.finish_le`](lean/Collatz/Rates/Suffix.lean#L30) · [`Collatz.Rates.end_height`](lean/Collatz/Rates/Suffix.lean#L37)
- [`Collatz.Rates.safe_suffix`](lean/Collatz/Rates/Suffix.lean#L63) · [`Collatz.Rates.slice_forward`](lean/Collatz/Rates/Suffix.lean#L91) · [`Collatz.Rates.slice_reverse`](lean/Collatz/Rates/Suffix.lean#L99)

<a id="r3-5"></a>

### Lemma 3.5 · Discrete integration by parts

[`lem:moments`](paper/main.tex#L836) · [Audit](lean/Audit/Statements.lean#L199)

The binomial integration identity holds for arbitrary real functions on natural counts, with the stated moment bounds.

- [`Collatz.Rates.stein`](lean/Collatz/Rates/Moments.lean#L39) · [`Collatz.Rates.mean`](lean/Collatz/Rates/Moments.lean#L63) · [`Collatz.Rates.variance`](lean/Collatz/Rates/Moments.lean#L68)
- [`Collatz.Rates.fourth`](lean/Collatz/Rates/Moments.lean#L81) · [`Collatz.Rates.fourth_le`](lean/Collatz/Rates/Moments.lean#L94) · [`Collatz.Rates.mean_abs_upper`](lean/Collatz/Rates/Moments.lean#L108)
- [`Collatz.Rates.mean_abs_lower`](lean/Collatz/Rates/Moments.lean#L132)

<a id="r3-6"></a>

### Lemma 3.6 · Local mass

[`lem:atom`](paper/main.tex#L873) · [Audit](lean/Audit/Statements.lean#L215)

Uniform upper bound and a lower bound with the specified displacement and length conditions.

- [`Collatz.Rates.atom_upper`](lean/Collatz/Rates/Atoms.lean#L51) · [`Collatz.Rates.atom_lower`](lean/Collatz/Rates/Atoms.lean#L73)

<a id="r3-7"></a>

### Lemma 3.7 · One barrier

[`lem:one`](paper/main.tex#L896) · [Audit](lean/Audit/Statements.lean#L221)

Both signs are covered by the condition that the square of the sign is one.

- [`Collatz.Rates.stay_upper`](lean/Collatz/Rates/Barrier.lean#L135)

<a id="r3-8"></a>

### Lemma 3.8 · Constrained endpoint

[`lem:ballot`](paper/main.tex#L926) · [Audit](lean/Audit/Statements.lean#L225)

Nonnegative initial and final heights, with the explicit constant 72.

- [`Collatz.Rates.ballot`](lean/Collatz/Rates/Ballot.lean#L110)

<a id="r3-9"></a>

### Lemma 3.9 · Number of good starting indices

[`lem:rot`](paper/main.tex#L949) · [Audit](lean/Audit/Statements.lean#L229)

The deterministic count includes repeated cyclic readings. The probability estimate allows distinct word bias and barrier slope.

- [`Collatz.Rates.good_indices`](lean/Collatz/Rates/Indices.lean#L19)
- [`Collatz.Rates.good_rotations`](lean/Collatz/Rates/Rotations.lean#L96) · [`Collatz.Rates.rotation_bound`](lean/Collatz/Rates/Rotations.lean#L110)

<a id="r3-10"></a>

### Lemma 3.10 · Geometric weights

[`lem:geom`](paper/main.tex#L985) · [Audit](lean/Audit/Statements.lean#L237)

Finite quadratic sums and single terms at arbitrary cutoffs.

- [`Collatz.Rates.geom_bound`](lean/Collatz/Rates/Geometric.lean#L48) · [`Collatz.Rates.geom_term`](lean/Collatz/Rates/Geometric.lean#L58)

<a id="r3-11"></a>

### Proposition 3.11 · Square upper bounds

[`prop:squp`](paper/main.tex#L996) · [Audit](lean/Audit/Statements.lean#L243)

Both upper bounds for horizons at least 24.

- [`Collatz.Rates.square_survival_upper`](lean/Collatz/Rates/SquareUpper.lean#L93) · [`Collatz.Rates.square_endpoint_upper`](lean/Collatz/Rates/SquareUpper.lean#L86)

<a id="r3-12"></a>

### Proposition 3.12 · A common lower layer

[`prop:sqlo`](paper/main.tex#L1027) · [Audit](lean/Audit/Statements.lean#L249)

The seed valuation is three. The length and variance conditions are exactly those in the statement.

- [`Collatz.Rates.Ready`](lean/Collatz/Rates/SquareSeed.lean#L20)
- [`Collatz.Rates.square_survival_lower`](lean/Collatz/Rates/SquareLower.lean#L64) · [`Collatz.Rates.square_endpoint_lower`](lean/Collatz/Rates/SquareLower.lean#L54) · [`Collatz.Rates.ready_eventually`](lean/Collatz/Rates/SquareLower.lean#L20)

<a id="r3-13"></a>

### Lemma 3.13 · Waiting for a zero

[`lem:waiting`](paper/main.tex#L1058) · [Audit](lean/Audit/Statements.lean#L259)

The zero count is fixed while the length varies. Padding may add up to the degree in ones.

- [`Collatz.Rates.waiting`](lean/Collatz/Rates/Zeros.lean#L65) · [`Collatz.Rates.waiting_upper`](lean/Collatz/Rates/Zeros.lean#L70) · [`Collatz.Rates.waiting_lower`](lean/Collatz/Rates/Zeros.lean#L93)
- [`Collatz.Rates.hit_pad`](lean/Collatz/Rates/Zeros.lean#L109)

<a id="r3-14"></a>

### Proposition 3.14 · Higher-degree upper bound

[`prop:hiup`](paper/main.tex#L1075) · [Audit](lean/Audit/Statements.lean#L269)

The cutoff and waiting identity give the stated constant when the full prefix fits.

- [`Collatz.Rates.higher_endpoint_upper`](lean/Collatz/Rates/HigherUpper.lean#L80)

<a id="r3-15"></a>

### Lemma 3.15 · A window of lengths

[`lem:window`](paper/main.tex#L1094) · [Audit](lean/Audit/Statements.lean#L273)

The explicit size condition supplies all three window inequalities and holds eventually.

- [`Collatz.Rates.Window`](lean/Collatz/Rates/Window.lean#L25) · [`Collatz.Rates.window_exists`](lean/Collatz/Rates/Window.lean#L39) · [`Collatz.Rates.windows_eventually`](lean/Collatz/Rates/Window.lean#L77)

<a id="r3-16"></a>

### Lemma 3.16 · Rounding the lengths

[`lem:padding`](paper/main.tex#L1121) · [Audit](lean/Audit/Statements.lean#L281)

Rounding to a strictly longer suffix and the reverse cyclic bound give the lower mass at zero excess.

- [`Collatz.Rates.Window.padding`](lean/Collatz/Rates/Window.lean#L84)
- [`Collatz.Rates.layers_lower`](lean/Collatz/Rates/Padded.lean#L93)

<a id="r3-17"></a>

### Proposition 3.17 · Higher-degree lower bound

[`prop:hilo`](paper/main.tex#L1160) · [Audit](lean/Audit/Statements.lean#L287)

Uses the window from Lemma 3.15 and the exact retained-layer constant.

- [`Collatz.Rates.higher_survival_lower`](lean/Collatz/Rates/Padded.lean#L119) · [`Collatz.Rates.hiLower`](lean/Collatz/Rates/Padded.lean#L107)

<a id="r3-18"></a>

### Corollary 3.18 · Recovery at the lowest endpoint

[`cor:recovery`](paper/main.tex#L1176) · [Audit](lean/Audit/Main.lean#L52)

The count is the least possible endpoint count. The mass factor is two divided by two to the power of the degree. The event is also expressed using the literal first descent time.

- [`Collatz.Rates.Lowest`](lean/Collatz/Rates/Recovery.lean#L103) · [`Collatz.Rates.lowest_lower`](lean/Collatz/Rates/Recovery.lean#L105) · [`Collatz.Rates.lowest_recovery`](lean/Collatz/Rates/Recovery.lean#L135)
- [`Collatz.Rates.recovery_probability`](lean/Collatz/Rates/Recovery.lean#L89) · [`Collatz.Rates.higher_separation`](lean/Collatz/Rates/Recovery.lean#L162)
- [`Collatz.Passage.recovered_eq`](lean/Collatz/Passage.lean#L130)

<a id="sec4"></a>

## 4. Positive Bridges and the Square Case

<a id="r4-1"></a>

### Lemma 4.1 · A marked step

[`lem:marked`](paper/main.tex#L1251) · [Audit](lean/Audit/Statements.lean#L293)

Valid at every real height and for both signs. The empty right word is allowed.

- [`Collatz.Bridge.Line.ladder`](lean/Collatz/Bridge/Ladder.lean#L48)
- [`Collatz.Bridge.Line.marked_identity`](lean/Collatz/Bridge/Rotation.lean#L59)

<a id="r4-2"></a>

### Lemma 4.2 · Local mass at a bounded displacement

[`lem:stirling`](paper/main.tex#L1289) · [Audit](lean/Audit/Statements.lean#L299)

Uniform over compatible points of bounded displacement. The negative sign uses the flipped line.

- [`Collatz.Bridge.Line.local_limit`](lean/Collatz/Bridge/Local.lean#L61)
- [`Collatz.Bridge.Line.regular_standard`](lean/Collatz/Bridge/Lattice.lean#L22) · [`Collatz.Bridge.Line.Regular.flip`](lean/Collatz/Bridge/Lattice.lean#L24)

<a id="r4-3"></a>

### Lemma 4.3 · One positive end

[`lem:positive`](paper/main.tex#L1315) · [Audit](lean/Audit/Statements.lean#L307)

Uniform over the moving lattice, with both normalizations and a strict cutoff in the renewal function.

- [`Collatz.Bridge.Line.positive`](lean/Collatz/Bridge/Positive.lean#L91) · [`Collatz.Bridge.Line.positive_rt`](lean/Collatz/Bridge/Positive.lean#L83)
- [`Collatz.Bridge.Line.renewal_bounds`](lean/Collatz/Bridge/Uniform.lean#L30)

<a id="r4-4"></a>

### Theorem 4.4 · A bounded bridge

[`thm:bridge`](paper/main.tex#L1352) · [Audit](lean/Audit/Statements.lean#L315)

Uniform for all bounded positive starts and ends with compatible difference. No separation from jump points is imposed.

- [`Collatz.Bridge.Line.no_tie`](lean/Collatz/Bridge/Lattice.lean#L83)
- [`Collatz.Bridge.Line.product_partition`](lean/Collatz/Bridge/Partition.lean#L72)
- [`Collatz.Bridge.Line.bounded_bridge`](lean/Collatz/Bridge/Uniform.lean#L59) · [`Collatz.Bridge.Line.slope_bridge`](lean/Collatz/Bridge/Uniform.lean#L73)

<a id="r4-5"></a>

### Lemma 4.5 · Large valuations for squares

[`lem:squaretail`](paper/main.tex#L1429) · [Audit](lean/Audit/Statements.lean#L325)

The tail inequality includes the last parameter valuation and zero cells outside the support.

- [`Collatz.SquareProfile.layer_size`](lean/Collatz/SquareProfile/Shell.lean#L56)
- [`Collatz.SquareProfile.joint_upper`](lean/Collatz/SquareProfile/Joint.lean#L37)
- [`Collatz.SquareProfile.omitted_bound`](lean/Collatz/SquareProfile/Bounds.lean#L77)

<a id="r4-6"></a>

### Theorem 4.6 · Square profiles, Main Theorem II(a)

[`thm:squareprofile`](paper/main.tex#L1448) · [Audit](lean/Audit/Main.lean#L64)

The integer cells and both approximating arrays are summable. The two scalar estimates follow after summing the absolute cell errors over the full quadrant.

- [`Collatz.SquareProfile.high_profile`](lean/Collatz/SquareProfile/Profiles.lean#L57) · [`Collatz.SquareProfile.safe_profile`](lean/Collatz/SquareProfile/Profiles.lean#L68)
- [`Collatz.SquareProfile.A₂_formula`](lean/Collatz/SquareProfile/Totals.lean#L71) · [`Collatz.SquareProfile.A₂_pos`](lean/Collatz/SquareProfile/Totals.lean#L81) · [`Collatz.SquareProfile.endpoint_total`](lean/Collatz/SquareProfile/Totals.lean#L108)
- [`Collatz.SquareProfile.survival_total`](lean/Collatz/SquareProfile/Totals.lean#L115)
- [`Collatz.Sampling.square_raw_cell`](lean/Collatz/Sampling.lean#L65)
- [`Collatz.SquareProfile.observed_sum`](lean/Collatz/SquareProfile/Bounds.lean#L33)
- [`Collatz.SquareProfile.prediction_sum`](lean/Collatz/SquareProfile/Dominated.lean#L74)
- [`Collatz.SquareProfile.error_sum`](lean/Collatz/SquareProfile/Profiles.lean#L21)

<a id="sec5"></a>

## 5. Reversed Walks and Higher Powers

<a id="r5-1"></a>

### Lemma 5.1 · Moving binomial mass

[`lem:movingbin`](paper/main.tex#L1513) · [Audit](lean/Audit/Statements.lean#L331)

The count may be any integer sequence. Feasibility eventually follows from the normalized displacement.

- [`Collatz.Fluctuations.moving_binomial`](lean/Collatz/Fluctuations/Moving.lean#L27)
- [`Collatz.Fluctuations.atom_gaussian`](lean/Collatz/Fluctuations/Local.lean#L52)

<a id="r5-2"></a>

### Lemma 5.2 · Normal approximation on a lattice

[`lem:mesh`](paper/main.tex#L1552) · [Audit](lean/Audit/Statements.lean#L337)

The two growth assumptions imply the interior condition on the mesh. “Mass at most one” includes finiteness of the sum. The Lean statement explicitly requires `Summable`. An inequality on a bare `tsum` would be insufficient because the convention for a divergent family also gives zero.

- [`Collatz.Fluctuations.mesh_of_growth`](lean/Collatz/Fluctuations/Moving.lean#L17)
- [`Collatz.Fluctuations.hist_integral`](lean/Collatz/Fluctuations/Integrals.lean#L39) · [`Collatz.Fluctuations.hist_error`](lean/Collatz/Fluctuations/Integrals.lean#L58)
- [`Collatz.Fluctuations.Mesh.test`](lean/Collatz/Fluctuations/Mass.lean#L27)
- [`Collatz.Fluctuations.Mesh.tail`](lean/Collatz/Fluctuations/Distribution.lean#L61)
- [`Collatz.Fluctuations.Mesh.absolute`](lean/Collatz/Fluctuations/Limit.lean#L60)
- [`Collatz.Fluctuations.grid_total`](lean/Collatz/Fluctuations/Tail.lean#L28) · [`Collatz.Fluctuations.grid_tail`](lean/Collatz/Fluctuations/Tail.lean#L36)

<a id="r5-3"></a>

### Lemma 5.3 · Lengths at a given endpoint

[`lem:lengths`](paper/main.tex#L1585) · [Audit](lean/Audit/Statements.lean#L355)

Any target zero count with displacement little-o of the square root is allowed. Values on discarded layers are set to zero.

- [`Collatz.Fluctuations.Target`](lean/Collatz/Fluctuations/Index.lean#L23) · [`Collatz.Fluctuations.target_of_bounded`](lean/Collatz/Fluctuations/Index.lean#L26)
- [`Collatz.Fluctuations.length_limit`](lean/Collatz/Fluctuations/Lengths.lean#L42)
- [`Collatz.Fluctuations.log_window`](lean/Collatz/Fluctuations/Window.lean#L50)
- [`Collatz.Fluctuations.spread_sq`](lean/Collatz/Fluctuations/Parameters.lean#L48)

<a id="r5-4"></a>

### Lemma 5.4 · A uniform reverse estimate

[`lem:reverse`](paper/main.tex#L1652) · [Audit](lean/Audit/Statements.lean#L367)

Uniform in all nonnegative thresholds. The finite reversed event includes time zero. An infinite independent process realizes the strict limit, including at atoms.

- [`Collatz.Reversal.psi_limit`](lean/Collatz/Reversal/Supremum.lean#L24)
- [`Collatz.Reversal.uniform_error`](lean/Collatz/Reversal/Iterate.lean#L46)
- [`Collatz.Reversal.safe_mass`](lean/Collatz/Reversal/Law.lean#L46)
- [`Collatz.Reversal.fixed_excess`](lean/Collatz/Reversal/Endpoint.lean#L61)
- [`Collatz.Oscillation.below_law`](lean/Collatz/Oscillation/Walk.lean#L145)
- [`Collatz.Oscillation.late_crossing`](lean/Collatz/Oscillation/Maximum.lean#L51) · [`Collatz.Oscillation.peak_attained`](lean/Collatz/Oscillation/Maximum.lean#L82) · [`Collatz.Oscillation.maximum_cdf`](lean/Collatz/Oscillation/Maximum.lean#L98)

<a id="r5-5"></a>

### Theorem 5.5 · Higher-degree profiles, Main Theorem II(b)

[`thm:profile`](paper/main.tex#L1732) · [Audit](lean/Audit/Main.lean#L86)

Absolute sums over all valuation and excess pairs, with a vanishing scaled remainder for the omitted layers. Both scalar probabilities refer to integer orbits.

- [`Collatz.HigherProfile.coeff_eq`](lean/Collatz/HigherProfile/Right.lean#L30)
- [`Collatz.HigherProfile.cutoff_negligible`](lean/Collatz/HigherProfile/Scale.lean#L40)
- [`Collatz.HigherProfile.joint_high`](lean/Collatz/HigherProfile/Totals.lean#L22) · [`Collatz.HigherProfile.joint_safe`](lean/Collatz/HigherProfile/Totals.lean#L31) · [`Collatz.HigherProfile.endpoint_profile`](lean/Collatz/HigherProfile/Totals.lean#L39)
- [`Collatz.HigherProfile.survival_profile`](lean/Collatz/HigherProfile/Totals.lean#L47)
- [`Collatz.Sampling.raw_cell`](lean/Collatz/Sampling.lean#L41)
- [`Collatz.HigherProfile.actual_sum`](lean/Collatz/HigherProfile/Scale.lean#L24)
- [`Collatz.HigherProfile.model_sum`](lean/Collatz/HigherProfile/Product.lean#L37)

<a id="sec6"></a>

## 6. Conditional Laws, Oscillations and Natural Boundaries

<a id="r6-1"></a>

### Lemma 6.1 · Conditioning and marginals

[`lem:condition`](paper/main.tex#L1786) · [Audit](lean/Audit/Statements.lean#L385)

The distance used by Lean is the sum of absolute differences. On probability laws this is twice total variation distance. The finite-mass assumptions include explicit `Summable` hypotheses for the arrays to which the normalization and marginal estimates apply.

- [`Collatz.SquareProfile.normalization_gap`](lean/Collatz/SquareProfile/Normalize.lean#L49)
- [`Collatz.SquareProfile.first_gap`](lean/Collatz/SquareProfile/Marginals.lean#L36) · [`Collatz.SquareProfile.second_gap`](lean/Collatz/SquareProfile/Marginals.lean#L42) · [`Collatz.SquareProfile.independence_gap`](lean/Collatz/SquareProfile/Marginals.lean#L79)

<a id="r6-2"></a>

### Corollary 6.2 · Conditional laws, Main Theorem II(c)

[`cor:valuation`](paper/main.tex#L1802) · [Audit](lean/Audit/Main.lean#L106)

Total variation applies on the discrete grid for both conditionings. The second marginal is approximated by the normalized [`Collatz.SquareProfile.rightWeight`](lean/Collatz/SquareProfile/Totals.lean#L26) or [`Collatz.HigherProfile.right`](lean/Collatz/HigherProfile/Right.lean#L20). For the endpoint this is exactly $(1-Z)Z^h$. For survival one normalizes $Z^{h+\delta_t}W_d(h+\delta_t)$, cancelling $Z^{\delta_t}$. The target varies with $t$. The standardized result uses bounded continuous tests against the normal density, and concentration uses tail probabilities.

- [`Collatz.Sampling.conditional_cell`](lean/Collatz/Sampling.lean#L57) · [`Collatz.Sampling.square_cell`](lean/Collatz/Sampling.lean#L61)
- [`Collatz.SquareProfile.high_valuation`](lean/Collatz/SquareProfile/Independence.lean#L42) · [`Collatz.SquareProfile.safe_valuation`](lean/Collatz/SquareProfile/Independence.lean#L54)
- [`Collatz.SquareProfile.left_support`](lean/Collatz/SquareProfile/Totals.lean#L60)
- [`Collatz.SquareProfile.independence`](lean/Collatz/SquareProfile/Independence.lean#L59)
- [`Collatz.HigherProfile.valuation`](lean/Collatz/HigherProfile/Conditioned.lean#L21) · [`Collatz.HigherProfile.valuation_grid`](lean/Collatz/HigherProfile/Conditioned.lean#L55)
- [`Collatz.HigherProfile.normal`](lean/Collatz/HigherProfile/Marginal.lean#L48)
- [`Collatz.HigherProfile.concentration`](lean/Collatz/HigherProfile/Tests.lean#L34)
- [`Collatz.HigherProfile.independent`](lean/Collatz/HigherProfile/Conditioned.lean#L32)
- [`Collatz.SquareProfile.conditional_sum`](lean/Collatz/SquareProfile/Independence.lean#L21)
- [`Collatz.HigherProfile.law_sum`](lean/Collatz/HigherProfile/Probability.lean#L24) · [`Collatz.HigherProfile.law_mass`](lean/Collatz/HigherProfile/Probability.lean#L32)

- [`Collatz.SquareProfile.excess`](lean/Collatz/Excess.lean#L23) · [`Collatz.SquareProfile.high_excess`](lean/Collatz/Excess.lean#L52) · [`Collatz.HigherProfile.excess`](lean/Collatz/Excess.lean#L33)
- [`Collatz.HigherProfile.high_excess`](lean/Collatz/Excess.lean#L56)

<a id="r6-3"></a>

### Proposition 6.3 · Atoms and jump sizes

[`prop:atoms`](paper/main.tex#L1890) · [Audit](lean/Audit/Main.lean#L144)

Time zero supplies the atom at zero. Jump i in the code corresponds to time i+1. The same proof works with a finite maximum law in higher degrees and the renewal measure in degree two. The last four entries sum the moving one-ended estimate and give the ratio $P_2(t)/\pi_t\to D_2 A_2/c_\alpha$, in that order.

- [`Collatz.Oscillation.maximum_law`](lean/Collatz/Oscillation/Maximum.lean#L116) · [`Collatz.Oscillation.noRise_eq`](lean/Collatz/Oscillation/Maximum.lean#L128)
- [`Collatz.Oscillation.anchor_pos`](lean/Collatz/Oscillation/Curve.lean#L49)
- [`Collatz.Oscillation.atoms_Iio`](lean/Collatz/Oscillation/Atoms.lean#L58)
- [`Collatz.Oscillation.curve_formula`](lean/Collatz/Oscillation/Curve.lean#L168)
- [`Collatz.Oscillation.curve_strict`](lean/Collatz/Oscillation/Sides.lean#L86) · [`Collatz.Oscillation.curve_left`](lean/Collatz/Oscillation/Sides.lean#L43) · [`Collatz.Oscillation.curve_right`](lean/Collatz/Oscillation/Sides.lean#L56)
- [`Collatz.Oscillation.jumps_pos`](lean/Collatz/Oscillation/Sides.lean#L23)
- [`Collatz.Oscillation.jump_formula`](lean/Collatz/Oscillation/Curve.lean#L109) · [`Collatz.Oscillation.jump_asymptotic`](lean/Collatz/Oscillation/Curve.lean#L115)
- [`Collatz.Oscillation.jump_total`](lean/Collatz/Oscillation/Sides.lean#L116)
- [`Collatz.Oscillation.peak_split`](lean/Collatz/Oscillation/Peak.lean#L119)
- [`Collatz.Oscillation.positiveLaw_apply`](lean/Collatz/Oscillation/Atoms.lean#L30) · [`Collatz.Oscillation.atoms_zero`](lean/Collatz/Oscillation/Atoms.lean#L97)
- [`Collatz.Oscillation.base_pos`](lean/Collatz/Oscillation/Curve.lean#L105) · [`Collatz.Oscillation.curve_eq`](lean/Collatz/Oscillation/Curve.lean#L153) · [`Collatz.Oscillation.jumps_sum`](lean/Collatz/Oscillation/Curve.lean#L102)
- [`Collatz.Boundary.fairCell_limit`](lean/Collatz/Boundary/FairRatio.lean#L21) · [`Collatz.Boundary.fairCell_sum`](lean/Collatz/Boundary/FairRatio.lean#L31) · [`Collatz.Boundary.fair_scaled`](lean/Collatz/Boundary/FairRatio.lean#L59)
- [`Collatz.Boundary.square_to_fair`](lean/Collatz/Boundary/FairRatio.lean#L95)

<a id="r6-4"></a>

### Corollary 6.4 · Jumps and the mean

[`cor:jumps`](paper/main.tex#L1981) · [Audit](lean/Audit/Main.lean#L190)

Scaled survival and the normalized ratio have distinct accumulation values. The mean is for scaled survival with its continuous factor retained.

- [`Collatz.Oscillation.phase_approx`](lean/Collatz/Oscillation/Sequences.lean#L108)
- [`Collatz.Oscillation.profile_bounds`](lean/Collatz/Oscillation/Curve.lean#L209)
- [`Collatz.Oscillation.profile_right`](lean/Collatz/Oscillation/Sides.lean#L135) · [`Collatz.Oscillation.unweighted`](lean/Collatz/Oscillation/Sides.lean#L151) · [`Collatz.Oscillation.unweighted_jump`](lean/Collatz/Oscillation/Sides.lean#L157)
- [`Collatz.Oscillation.distinct_limits`](lean/Collatz/Oscillation/Limits.lean#L123)
- [`Collatz.Oscillation.uniform_Ico`](lean/Collatz/Oscillation/Uniform.lean#L98)
- [`Collatz.Oscillation.integral_atoms`](lean/Collatz/Oscillation/Atoms.lean#L146)
- [`Collatz.Oscillation.cesaro`](lean/Collatz/Oscillation/Mean.lean#L103) · [`Collatz.Oscillation.mean_formula`](lean/Collatz/Oscillation/Mean.lean#L95)
- [`Collatz.Oscillation.curve_bounds`](lean/Collatz/Oscillation/Curve.lean#L196) · [`Collatz.Oscillation.factorA_pos`](lean/Collatz/Oscillation/Curve.lean#L55) · [`Collatz.Oscillation.factorL_pos`](lean/Collatz/Oscillation/Curve.lean#L61)

<a id="r6-5"></a>

### Corollary 6.5 · Covering numbers and empirical law

[`cor:gaps`](paper/main.tex#L2016) · [Audit](lean/Audit/Main.lean#L218)

Closed intervals of length epsilon cover the limit set of the normalized ratio. The empirical measure at code index N uses times 1 through N+1 so it is always a probability.

- [`Collatz.Oscillation.limits_eq`](lean/Collatz/Oscillation/Limits.lean#L72) · [`Collatz.Oscillation.limits_compact`](lean/Collatz/Oscillation/Limits.lean#L90) · [`Collatz.Oscillation.limits_perfect`](lean/Collatz/Oscillation/Limits.lean#L93)
- [`Collatz.Oscillation.limits_null`](lean/Collatz/Oscillation/Covers.lean#L130) · [`Collatz.Oscillation.lower_number`](lean/Collatz/Oscillation/Covers.lean#L91) · [`Collatz.Oscillation.upper_number`](lean/Collatz/Oscillation/Covers.lean#L105)
- [`Collatz.Oscillation.square_cover`](lean/Collatz/Oscillation/Number.lean#L93) · [`Collatz.Oscillation.higher_cover`](lean/Collatz/Oscillation/Number.lean#L151)
- [`Collatz.Oscillation.square_dimension`](lean/Collatz/Oscillation/Dimension.lean#L44) · [`Collatz.Oscillation.higher_dimension`](lean/Collatz/Oscillation/Dimension.lean#L56)
- [`Collatz.Oscillation.singular_continuous`](lean/Collatz/Oscillation/Empirical.lean#L87)
- [`Collatz.Oscillation.limit_pair`](lean/Collatz/Oscillation/Limits.lean#L111) · [`Collatz.Oscillation.missing_gap`](lean/Collatz/Oscillation/Limits.lean#L116)
- [`Collatz.Oscillation.empirical_limit`](lean/Collatz/Oscillation/Empirical.lean#L79)

<a id="r6-6"></a>

### Lemma 6.6 · Three Abel limits

[`lem:abel`](paper/main.tex#L2090) · [Audit](lean/Audit/Main.lean#L248)

The mean uses times 1 through N. The helper `cesaro_abel` takes summability at each interior radius. The theorem `geometric_of_bounded` derives that property from boundedness and proves the first limit with the paper's hypotheses. The other two limits take the mean and a uniform bound directly. The comparison with the integral has error at most 2.

- [`Collatz.Boundary.HasMean`](lean/Collatz/Boundary/Weighted.lean#L15)
- [`Collatz.Boundary.cesaro_abel`](lean/Collatz/Boundary/Abel.lean#L90)
- [`Collatz.Boundary.weighted_mean`](lean/Collatz/Boundary/Weighted.lean#L58) · [`Collatz.Boundary.series_weighted`](lean/Collatz/Boundary/Weighted.lean#L88)
- [`Collatz.Boundary.rootWeight`](lean/Collatz/Boundary/SquareRoot.lean#L17) · [`Collatz.Boundary.root_comparison`](lean/Collatz/Boundary/SquareRoot.lean#L34) · [`Collatz.Boundary.root_weight_limit`](lean/Collatz/Boundary/SquareRoot.lean#L109)
- [`Collatz.Boundary.root_abel`](lean/Collatz/Boundary/SquareRoot.lean#L125)
- [`Collatz.Boundary.logWeight`](lean/Collatz/Boundary/Weighted.lean#L96) · [`Collatz.Boundary.log_abel`](lean/Collatz/Boundary/Weighted.lean#L104)

- [`Collatz.Boundary.geometric_of_bounded`](lean/Collatz/Boundary/Convergence.lean#L29)

<a id="r6-7"></a>

### Theorem 6.7 · Natural boundary of the survival series

[`thm:boundary`](paper/main.tex#L2138) · [Audit](lean/Audit/Main.lean#L272)

The radius is $\exp(I_d)$ in every degree. Equation (19) gives the Fourier coefficient of the scaled survival profile. The statement `phaseCoeff_formula` uses $\log(1/Z)+2\pi i j$ for every integer $j$, and `phaseCoeff_order` uses `j.natAbs` for $|j|$. At the orbit directions the radial limit uses the function for $d\ge3$ and its first derivative multiplied by $\sqrt{1-r}$ for $d=2$. The limit vanishes in every other direction. The square series converges absolutely and uniformly on the closed disk. Unboundedness is local at every boundary point, for the derivative in degree two. Both proofs exclude any agreeing analytic germ.

- [`Collatz.Boundary.generating`](lean/Collatz/Boundary/Series.lean#L20) · [`Collatz.Boundary.summable_iff`](lean/Collatz/Boundary/Series.lean#L22) · [`Collatz.Boundary.analytic_inside`](lean/Collatz/Boundary/Series.lean#L49)
- [`Collatz.Boundary.firstBlock`](lean/Collatz/Boundary/Renewal.lean#L22) · [`Collatz.Boundary.renewal`](lean/Collatz/Boundary/Renewal.lean#L60) · [`Collatz.Boundary.fairSeries`](lean/Collatz/Boundary/Renewal.lean#L105)
- [`Collatz.Boundary.fair_summable`](lean/Collatz/Boundary/Renewal.lean#L107) · [`Collatz.Boundary.fair_ne_zero`](lean/Collatz/Boundary/Renewal.lean#L114)
- [`Collatz.Boundary.character`](lean/Collatz/Boundary/Characters.lean#L19) · [`Collatz.Boundary.direction`](lean/Collatz/Boundary/Characters.lean#L20) · [`Collatz.Boundary.character_phase`](lean/Collatz/Boundary/Characters.lean#L45)
- [`Collatz.Boundary.point`](lean/Collatz/Boundary/Fourier.lean#L17) · [`Collatz.Boundary.transform`](lean/Collatz/Boundary/Fourier.lean#L22)
- [`Collatz.Boundary.wave_transform`](lean/Collatz/Boundary/Characters.lean#L81)
- [`Collatz.Boundary.term_transform`](lean/Collatz/Boundary/Fourier.lean#L24) · [`Collatz.Boundary.transform_eq`](lean/Collatz/Boundary/Fourier.lean#L33) · [`Collatz.Boundary.transform_ne`](lean/Collatz/Boundary/Fourier.lean#L56)
- [`Collatz.Boundary.twisted_average`](lean/Collatz/Boundary/Averages.lean#L47)
- [`Collatz.Boundary.cesaro_abel`](lean/Collatz/Boundary/Abel.lean#L90)
- [`Collatz.Boundary.radial_limit`](lean/Collatz/Boundary/Series.lean#L76)
- [`Collatz.Boundary.dense_points`](lean/Collatz/Boundary/Density.lean#L41)
- [`Collatz.Boundary.unbounded`](lean/Collatz/Boundary/Main.lean#L35) · [`Collatz.Boundary.natural_boundary`](lean/Collatz/Boundary/Main.lean#L45)
- [`Collatz.Boundary.gf`](lean/Collatz/Boundary/Circle.lean#L17) · [`Collatz.Boundary.Converges`](lean/Collatz/Boundary/Circle.lean#L18) · [`Collatz.Boundary.Circle`](lean/Collatz/Boundary/Circle.lean#L22)
- [`Collatz.Boundary.Singular`](lean/Collatz/Boundary/Circle.lean#L19) · [`Collatz.Boundary.UnboundedAt`](lean/Collatz/Boundary/Circle.lean#L91) · [`Collatz.Boundary.Converges.continuous`](lean/Collatz/Boundary/Circle.lean#L42)
- [`Collatz.Boundary.Converges.euler`](lean/Collatz/Boundary/Circle.lean#L47)
- [`Collatz.Boundary.RegularSize.uniform`](lean/Collatz/Boundary/Rays.lean#L108)
- [`Collatz.Boundary.coefficient_order`](lean/Collatz/Boundary/Coefficients.lean#L59)
- [`Collatz.Boundary.OffOrbit`](lean/Collatz/Boundary/Spectrum.lean#L68) · [`Collatz.Boundary.trig_dense`](lean/Collatz/Boundary/Spectrum.lean#L23) · [`Collatz.Boundary.monomial_phase`](lean/Collatz/Boundary/Spectrum.lean#L70)
- [`Collatz.Boundary.outside_mean`](lean/Collatz/Boundary/Spectrum.lean#L101) · [`Collatz.Boundary.outside_profile`](lean/Collatz/Boundary/Spectrum.lean#L134) · [`Collatz.Boundary.higher_off`](lean/Collatz/Boundary/Spectrum.lean#L160)
- [`Collatz.Boundary.rescaled`](lean/Collatz/Boundary/Square.lean#L19) · [`Collatz.Boundary.square_size`](lean/Collatz/Boundary/Square.lean#L44) · [`Collatz.Boundary.RegularSize.closed`](lean/Collatz/Boundary/Square.lean#L56)
- [`Collatz.Boundary.square_deriv`](lean/Collatz/Boundary/Square.lean#L107) · [`Collatz.Boundary.square_constant_ne`](lean/Collatz/Boundary/Square.lean#L126)
- [`Collatz.Boundary.square_off`](lean/Collatz/Boundary/Spectrum.lean#L151)
- [`Collatz.Boundary.square_unbounded`](lean/Collatz/Boundary/Square.lean#L131) · [`Collatz.Boundary.square_circle`](lean/Collatz/Boundary/Square.lean#L135)
- [`Collatz.Boundary.direction_pow`](lean/Collatz/Boundary/Rays.lean#L23) · [`Collatz.Boundary.orbit_negative`](lean/Collatz/Boundary/Rays.lean#L26) · [`Collatz.Boundary.gf_conj`](lean/Collatz/Boundary/Rays.lean#L29)
- [`Collatz.Boundary.higher_negative`](lean/Collatz/Boundary/Rays.lean#L40) · [`Collatz.Boundary.square_negative`](lean/Collatz/Boundary/Rays.lean#L47)

- [`Collatz.Boundary.not_ordered_on_or_outside`](lean/Collatz/Boundary/Convergence.lean#L40) · [`Collatz.Boundary.Circle.not_ordered_outside`](lean/Collatz/Boundary/Convergence.lean#L58) · [`Collatz.Boundary.phaseCoeff`](lean/Collatz/Boundary/IntegerRays.lean#L22)
- [`Collatz.Boundary.phaseCoeff_neg`](lean/Collatz/Boundary/IntegerRays.lean#L36) · [`Collatz.Boundary.rayPoint`](lean/Collatz/Boundary/IntegerRays.lean#L25) · [`Collatz.Boundary.phaseCoeff_formula`](lean/Collatz/Boundary/IntegerRays.lean#L54)
- [`Collatz.Boundary.phaseCoeff_order`](lean/Collatz/Boundary/IntegerRays.lean#L67) · [`Collatz.Boundary.higher_radial_int`](lean/Collatz/Boundary/IntegerRays.lean#L77) · [`Collatz.Boundary.square_radial_int`](lean/Collatz/Boundary/IntegerRays.lean#L86)

<a id="r6-8"></a>

### Corollary 6.8 · Sharp boundary regularity for squares

[`cor:holder`](paper/main.tex#L2249) · [Audit](lean/Audit/Main.lean#L392)

The numerator is the boundary value minus the interior value. At $w_{2,j}$ the constant is $2\sqrt{\pi}\,C_{2,j}$. The zero limit elsewhere follows from the derivative result. Sharpness quantifies over every boundary point, every neighborhood, every exponent above $1/2$ and every proposed constant. It is a two-point estimate on the closed disk.

- [`Collatz.Boundary.radial_continuous`](lean/Collatz/Boundary/Cusp.lean#L20) · [`Collatz.Boundary.radial_project`](lean/Collatz/Boundary/Cusp.lean#L26) · [`Collatz.Boundary.radial_cusp`](lean/Collatz/Boundary/Cusp.lean#L53)
- [`Collatz.Boundary.square_cusp`](lean/Collatz/Boundary/Cusp.lean#L62)
- [`Collatz.Boundary.cusp_negative`](lean/Collatz/Boundary/Rays.lean#L87) · [`Collatz.Boundary.RegularSize.cusp_zero`](lean/Collatz/Boundary/Rays.lean#L119)
- [`Collatz.Boundary.power_difference`](lean/Collatz/Boundary/Holder.lean#L20) · [`Collatz.Boundary.series_difference`](lean/Collatz/Boundary/Holder.lean#L59) · [`Collatz.Boundary.holder_of_cusp`](lean/Collatz/Boundary/Holder.lean#L76)
- [`Collatz.Boundary.square_holder`](lean/Collatz/Boundary/Holder.lean#L118) · [`Collatz.Boundary.cusp_sharp`](lean/Collatz/Boundary/Holder.lean#L122) · [`Collatz.Boundary.square_sharp`](lean/Collatz/Boundary/Holder.lean#L154)

<a id="r6-9"></a>

### Corollary 6.9 · The conditional probability series

[`cor:conditional-boundary`](paper/main.tex#L2284) · [Audit](lean/Audit/Main.lean#L418)

The coefficients are `Rates.conditional` before multiplication by t. The auxiliary average uses `Oscillation.ratio`. The derivative frequency `freq j` is $-2\pi i j$, so the real part in `curveCoeff_sign` is positive with the opposite sign from the display in the paper. The normalization is reciprocal logarithmic for squares and $1-r$ for higher powers.

- [`Collatz.Boundary.curveCoeff`](lean/Collatz/Boundary/ConditionalFourier.lean#L17) · [`Collatz.Boundary.curveCoeff_zero`](lean/Collatz/Boundary/ConditionalFourier.lean#L31) · [`Collatz.Boundary.curveCoeff_jumps`](lean/Collatz/Boundary/ConditionalFourier.lean#L65)
- [`Collatz.Boundary.direction_not_one`](lean/Collatz/Boundary/ConditionalFourier.lean#L97) · [`Collatz.Boundary.curveCoeff_sign`](lean/Collatz/Boundary/ConditionalFourier.lean#L108) · [`Collatz.Boundary.curveCoeff_ne`](lean/Collatz/Boundary/ConditionalFourier.lean#L125)
- [`Collatz.Boundary.ratioTwisted_average`](lean/Collatz/Boundary/Conditional.lean#L46) · [`Collatz.Boundary.conditional_inside`](lean/Collatz/Boundary/Conditional.lean#L63) · [`Collatz.Boundary.clock`](lean/Collatz/Boundary/Conditional.lean#L78)
- [`Collatz.Boundary.clock_limit`](lean/Collatz/Boundary/Conditional.lean#L80) · [`Collatz.Boundary.radial_of_ratio`](lean/Collatz/Boundary/Conditional.lean#L89) · [`Collatz.Boundary.conditional_radial`](lean/Collatz/Boundary/Conditional.lean#L117)
- [`Collatz.Boundary.conditional_negative`](lean/Collatz/Boundary/Rays.lean#L56) · [`Collatz.Boundary.conditional_off`](lean/Collatz/Boundary/Rays.lean#L62)
- [`Collatz.Boundary.conditional_unbounded`](lean/Collatz/Boundary/Conditional.lean#L122) · [`Collatz.Boundary.conditional_circle`](lean/Collatz/Boundary/Conditional.lean#L129)

- [`Collatz.Boundary.conditional_radial_int`](lean/Collatz/Boundary/IntegerRays.lean#L95)

<a id="sec7"></a>

## 7. The Effect of Changing the Shift

<a id="r7-1"></a>

### Proposition 7.1 · A second exact parity law

[`prop:minusword`](paper/main.tex#L2357) · [Audit](lean/Audit/Statements.lean#L395)

The same-parameter meeting concerns even degree and positive valuation. Odd degree only requires a coupling of counts.

- [`Collatz.Powers.Second.word_eq`](lean/Collatz/Powers/SecondWords.lean#L66) · [`Collatz.Powers.Second.prefix_count`](lean/Collatz/Powers/SecondWords.lean#L56)
- [`Collatz.Powers.Second.suffix_uniform`](lean/Collatz/Powers/SecondLaw.lean#L54) · [`Collatz.Powers.Second.word_distribution`](lean/Collatz/Powers/SecondLaw.lean#L120)
- [`Collatz.Powers.Second.counted_meeting`](lean/Collatz/Powers/SecondWords.lean#L86)
- [`Collatz.Powers.Second.actual_survival`](lean/Collatz/Powers/SecondEvents.lean#L39) · [`Collatz.Powers.Second.actual_endpoint`](lean/Collatz/Powers/SecondEvents.lean#L48)

<a id="r7-2"></a>

### Corollary 7.2 · One recursion for the second shift

[`cor:minuscount`](paper/main.tex#L2401) · [Audit](lean/Audit/Statements.lean#L411)

The shift by two uses only the odd-parameter contribution. The three counts at horizon 14 are exact.

- [`Collatz.Powers.Second.even_fails`](lean/Collatz/Powers/SecondEvents.lean#L58) · [`Collatz.Powers.Second.survival_paths`](lean/Collatz/Powers/SecondEvents.lean#L132) · [`Collatz.Powers.Second.sample_fourteen`](lean/Collatz/Powers/SecondEvents.lean#L147)

<a id="r7-3"></a>

### Lemma 7.3 · Endpoint comparison at finite time

[`lem:comparison`](paper/main.tex#L2417) · [Audit](lean/Audit/Statements.lean#L419)

The finite identity holds on each positive valuation, including the upper endpoint of the valuation range, under the displayed size condition.

- [`Collatz.ShiftComparison.layer_equal`](lean/Collatz/ShiftComparison/Layers.lean#L38)
- [`Collatz.ShiftComparison.threshold_layer`](lean/Collatz/ShiftComparison/Exact.lean#L36)
- [`Collatz.ShiftComparison.odd_block`](lean/Collatz/ShiftComparison/Layers.lean#L55)
- [`Collatz.ShiftComparison.exact_endpoint`](lean/Collatz/ShiftComparison/Exact.lean#L64)

<a id="r7-4"></a>

### Lemma 7.4 · A fixed prefix

[`lem:fixed`](paper/main.tex#L2448) · [Audit](lean/Audit/Statements.lean#L429)

The horizon satisfies $t\ge n$. An arbitrary prescribed word is allowed for the endpoint. Only the survival asymptotic requires viability. A failed prefix forces survival mass zero in this range. [`Collatz.FixedPrefix.after`](lean/Collatz/FixedPrefix/After.lean#L17) tests a concatenation of length $n+(t-n)_{\mathbb N}=\max(n,t)$. Its value for $t<n$ is outside the observation convention of Lemma 7.4.

- [`Collatz.FixedPrefix.word_endpoint`](lean/Collatz/FixedPrefix/After.lean#L39) · [`Collatz.FixedPrefix.word_survival`](lean/Collatz/FixedPrefix/After.lean#L47) · [`Collatz.FixedPrefix.nonviable`](lean/Collatz/FixedPrefix/After.lean#L34)
- [`Collatz.FixedPrefix.fixed_total`](lean/Collatz/FixedPrefix/Totals.lean#L53)
- [`Collatz.Local.prefix_test`](lean/Collatz/Local/Words.lean#L140) · [`Collatz.Local.Zoom.mass_eq`](lean/Collatz/Local/Words.lean#L163)

<a id="r7-5"></a>

### Theorem 7.5 · Survival and endpoints for the second shift

[`thm:minus`](paper/main.tex#L2493) · [Audit](lean/Audit/Main.lean#L454)

Both event profiles or ratios and both conditional orders use the same horizon. The higher-degree threshold loss is the parity of the degree.

- [`Collatz.FixedPrefix.second_survival`](lean/Collatz/FixedPrefix/Odds.lean#L62) · [`Collatz.FixedPrefix.odd_endpoint`](lean/Collatz/FixedPrefix/Odds.lean#L72)
- [`Collatz.ShiftComparison.survival_ratio`](lean/Collatz/ShiftComparison/Limits.lean#L76) · [`Collatz.ShiftComparison.higher_ratio`](lean/Collatz/ShiftComparison/Limits.lean#L40)
- [`Collatz.ShiftComparison.conditional_order`](lean/Collatz/ShiftComparison/Order.lean#L45)
- [`Collatz.ShiftComparison.second_square`](lean/Collatz/ShiftComparison/Square.lean#L35)
- [`Collatz.ShiftComparison.second_square_conditional`](lean/Collatz/ShiftComparison/SquareOrder.lean#L67)
- [`Collatz.ShiftComparison.survival_order`](lean/Collatz/ShiftComparison/Order.lean#L36) · [`Collatz.ShiftComparison.endpoint_order`](lean/Collatz/ShiftComparison/Order.lean#L41)
- [`Collatz.ShiftComparison.second_square_order`](lean/Collatz/ShiftComparison/SquareOrder.lean#L61)
- [`Collatz.Passage.second_shift`](lean/Collatz/Passage.lean#L82) · [`Collatz.Passage.second_condition`](lean/Collatz/Passage.lean#L94)

<a id="r7-6"></a>

### Corollary 7.6 · Transfer from squares and the second shift

[`cor:transfer`](paper/main.tex#L2559) · [Audit](lean/Audit/Main.lean#L480)

The hypothesis is a positive finite limit of $a_t/P_2(t)$. The derivative comparison holds eventually for all unit directions at once. `Tracks.holder` uses nonnegativity for every coefficient. Assign zero to any unused coefficient at index zero. The sums start at one. The second shift has the constant in Theorem 7.5. Fair words give the reciprocal of the ratio in Proposition 6.3, and the series omits the empty word.

- [`Collatz.Boundary.Tracks`](lean/Collatz/Boundary/Transfer.lean#L21) · [`Collatz.Boundary.Tracks.error`](lean/Collatz/Boundary/Transfer.lean#L27) · [`Collatz.Boundary.Tracks.regular`](lean/Collatz/Boundary/Transfer.lean#L40)
- [`Collatz.Boundary.Tracks.budget_limit`](lean/Collatz/Boundary/Transfer.lean#L58) · [`Collatz.Boundary.Tracks.uniform`](lean/Collatz/Boundary/Transfer.lean#L90) · [`Collatz.Boundary.Tracks.transmit`](lean/Collatz/Boundary/Transfer.lean#L109)
- [`Collatz.Boundary.Tracks.radial`](lean/Collatz/Boundary/Transfer.lean#L122)
- [`Collatz.Boundary.Tracks.negative`](lean/Collatz/Boundary/Rays.lean#L80) · [`Collatz.Boundary.Tracks.off`](lean/Collatz/Boundary/Rays.lean#L75)
- [`Collatz.Boundary.Tracks.unbounded`](lean/Collatz/Boundary/Transfer.lean#L127) · [`Collatz.Boundary.Tracks.circle`](lean/Collatz/Boundary/Transfer.lean#L132) · [`Collatz.Boundary.Tracks.cusp`](lean/Collatz/Boundary/Transfer.lean#L136)
- [`Collatz.Boundary.Tracks.holder`](lean/Collatz/Boundary/Rays.lean#L94) · [`Collatz.Boundary.Tracks.sharp`](lean/Collatz/Boundary/Rays.lean#L99)
- [`Collatz.Boundary.second_tracks`](lean/Collatz/Boundary/Transfer.lean#L147)
- [`Collatz.Boundary.fair_tracks`](lean/Collatz/Boundary/FairRatio.lean#L79)

<a id="r7-7"></a>

### Corollary 7.7 · Exact survival in odd degree

[`cor:odd-fair`](paper/main.tex#L2596) · [Audit](lean/Audit/Main.lean#L514)

The assumptions $2\le d$, $d\bmod 2=1$ and $t>0$ say exactly that the degree is odd and at least three and that the observation is nonempty. Even parameters fail at the first step. For the odd half the forced length is one. The remaining fair law is identified with the suffix in `first_bit`, including the empty suffix at $t=1$.

The first equality below is coefficientwise, and `odd_second_path` uses the actual first descent time. The second equality is an identity of values on the entire closed disk $|z|\le e^{I_2}$.

$$
P_d^{[-2]}(t)=\pi_t,\qquad \sum_{n\ge1}P_d^{[-2]}(n)z^n=\Pi(z)-1.
$$

The constant term is `empty_mass`. The proof uses absolute summability before separating it. There is no claim of equality of totalized infinite sums outside this disk or of an analogous endpoint identity.

- [`Collatz.FixedPrefix.survival_only`](lean/Collatz/FixedPrefix/Odds.lean#L31) · [`Collatz.FixedPrefix.odd_layer`](lean/Collatz/FixedPrefix/Second.lean#L60) · [`Collatz.Boundary.first_bit`](lean/Collatz/Boundary/Renewal.lean#L25)
- [`Collatz.Boundary.empty_mass`](lean/Collatz/Boundary/Renewal.lean#L88) · [`Collatz.Boundary.one_bit_chance`](lean/Collatz/Boundary/OddShift.lean#L24) · [`Collatz.Boundary.odd_second_survival`](lean/Collatz/Boundary/OddShift.lean#L39)
- [`Collatz.Boundary.odd_second_path`](lean/Collatz/Boundary/OddShift.lean#L45) · [`Collatz.Boundary.odd_second_series`](lean/Collatz/Boundary/OddShift.lean#L51)

<a id="sec8"></a>

## 8. A 2-Adic Criterion for Polynomial Starting Values

<a id="r8-1"></a>

### Theorem 8.1 · Polynomial starts, Main Theorem III

[`thm:general`](paper/main.tex#L2694) · [Audit](lean/Audit/Main.lean#L532)

Only the branch with a regular admissible parameter assumes limiting frequencies, and only at admissible critical images. The weak reverse inequalities yield just the exponent. Strict reverse inequalities give a convergent positive series for the ratio.

- [`Collatz.Local.polynomial`](lean/Collatz/Polynomial/Main.lean#L20)
- [`Collatz.Local.Starts.transfer`](lean/Collatz/Local/Integer.lean#L105)
- [`Collatz.Local.Starts.haar`](lean/Collatz/Local/Haar.lean#L123)
- [`Collatz.Local.survival_positive`](lean/Collatz/Polynomial/Consequences.lean#L21)
- [`Collatz.Local.optimum`](lean/Collatz/Polynomial/Frequency.lean#L100) · [`Collatz.Local.bias_rate`](lean/Collatz/Polynomial/Frequency.lean#L123)
- [`Collatz.Local.light_survival`](lean/Collatz/Polynomial/Upper.lean#L142)
- [`Collatz.Local.heavy_survival`](lean/Collatz/Polynomial/Lower.lean#L135) · [`Collatz.Local.poly_rate`](lean/Collatz/Polynomial/Lower.lean#L157)
- [`Collatz.Local.strict_improvement`](lean/Collatz/Polynomial/Frequency.lean#L111)
- [`Collatz.Local.boundary_rate`](lean/Collatz/Polynomial/Consequences.lean#L31)
- [`Collatz.Local.strict_ratio`](lean/Collatz/Polynomial/Ratios.lean#L173)
- [`Collatz.Local.Partition.survival_constant`](lean/Collatz/Polynomial/Constants.lean#L181) · [`Collatz.Local.jointCoeff_safe`](lean/Collatz/Polynomial/Constants.lean#L216)
- [`Collatz.Local.no_regular`](lean/Collatz/Polynomial/Empty.lean#L85) · [`Collatz.Local.eventually_zero`](lean/Collatz/Polynomial/Empty.lean#L95)
- [`Collatz.Passage.polynomial`](lean/Collatz/Passage.lean#L105) · [`Collatz.Passage.polynomial_condition`](lean/Collatz/Passage.lean#L111)

<a id="r8-2"></a>

### Lemma 8.2 · Parameter balls

[`lem:local`](paper/main.tex#L2735) · [Audit](lean/Audit/Statements.lean#L443)

A finite choice of disjoint neighborhoods isolates the critical centers. Each shell in those neighborhoods splits into equal subballs with exact image depth, regularity and initial agreement. The conditional image law is proved as an equality of Borel probability measures.

- [`Collatz.Local.critical_finite`](lean/Collatz/Local/Charts.lean#L171)
- [`Collatz.Local.parameter_balls`](lean/Collatz/Local/Partition.lean#L132)
- [`Collatz.Local.partition_exists`](lean/Collatz/Polynomial/Constants.lean#L33)
- [`Collatz.Local.shell_subballs`](lean/Collatz/Local/Partition.lean#L36)
- [`Collatz.Local.valuation_mass`](lean/Collatz/Local/Haar.lean#L143) · [`Collatz.Local.cyl_mass`](lean/Collatz/Local/Haar.lean#L52) · [`Collatz.Local.critical_null`](lean/Collatz/Local/Haar.lean#L112)
- [`Collatz.Local.charts`](lean/Collatz/Local/Charts.lean#L210)
- [`Collatz.Local.Charts.prefix`](lean/Collatz/Local/Partition.lean#L71)
- [`Collatz.Local.Zoom.image`](lean/Collatz/Local/Haar.lean#L166) · [`Collatz.Local.Zoom.haar`](lean/Collatz/Local/Haar.lean#L98)
- [`Collatz.Local.Zoom.mass_eq`](lean/Collatz/Local/Words.lean#L163) · [`Collatz.Local.Zoom.extend`](lean/Collatz/Local/Words.lean#L218)
- [`Collatz.Local.local_factor`](lean/Collatz/Local/Charts.lean#L84) · [`Collatz.Local.critical_iff`](lean/Collatz/Local/Charts.lean#L89)
- [`Collatz.Local.Zoom.pushforward`](lean/Collatz/Local/Pushforward.lean#L65)

<a id="r8-3"></a>

### Proposition 8.3 · Endpoint moments

[`prop:polymoment`](paper/main.tex#L2783) · [Audit](lean/Audit/Main.lean#L570)

The moment uses [`Collatz.Local.mean`](lean/Collatz/Local/Integer.lean#L75) with the integer input $Y_f(m)$ and no path condition. The transfer to the raw polynomial is eventual. The logarithm of $M(z)=(1+z)/2$ is `fairLog`. The rate requires $z>0$ and limiting frequencies at every critical image, including inadmissible ones.

- [`Collatz.Local.Starts.moment`](lean/Collatz/Local/Integer.lean#L134)
- [`Collatz.Local.Zoom.moment_eq`](lean/Collatz/Polynomial/Moments.lean#L44) · [`Collatz.Local.moment_layers`](lean/Collatz/Polynomial/Moments.lean#L100) · [`Collatz.Local.largest_moment`](lean/Collatz/Polynomial/Moments.lean#L154)
- [`Collatz.Local.endpoint_moment`](lean/Collatz/Polynomial/Moments.lean#L214)

<a id="r8-4"></a>

### Proposition 8.4 · Computing the critical rate

[`prop:optimizer`](paper/main.tex#L2820) · [Audit](lean/Audit/Statements.lean#L475)

For a positive cost and frequency at least the slope. The root is unique in the indicated open interval, and the endpoint share is included.

- [`Collatz.CriticalRate.regular_minimum`](lean/Collatz/CriticalRate/Solution.lean#L20)
- [`Collatz.CriticalRate.choose_bias`](lean/Collatz/CriticalRate/Choice.lean#L45)
- [`Collatz.CriticalRate.improved_minimum`](lean/Collatz/CriticalRate/Solution.lean#L29)
- [`Collatz.CriticalRate.optimal_share`](lean/Collatz/CriticalRate/Cost.lean#L66) · [`Collatz.CriticalRate.share_range`](lean/Collatz/CriticalRate/Cost.lean#L61)
- [`Collatz.CriticalRate.improvement_iff`](lean/Collatz/CriticalRate/Solution.lean#L40)
- [`Collatz.Local.Frequency.lower`](lean/Collatz/Polynomial/Frequency.lean#L41)
- [`Collatz.Local.share_at_slope`](lean/Collatz/Polynomial/Consequences.lean#L42)

<a id="r8-5"></a>

### Corollary 8.5 · Endpoint comparison

[`cor:simple`](paper/main.tex#L2996) · [Audit](lean/Audit/Main.lean#L582)

Local degree two at every critical parameter, including the empty case. Neither admissibility nor a limiting frequency is assumed.

- [`Collatz.Local.simple_weights`](lean/Collatz/Polynomial/Ratios.lean#L95) · [`Collatz.Local.simple_endpoint`](lean/Collatz/Polynomial/Ratios.lean#L181)
- [`Collatz.Local.Partition.endpoint_constant`](lean/Collatz/Polynomial/Constants.lean#L201) · [`Collatz.Local.jointCoeff_high`](lean/Collatz/Polynomial/Constants.lean#L227)

<a id="r8-6"></a>

### Corollary 8.6 · Three cubics

[`cor:cubics`](paper/main.tex#L3026) · [Audit](lean/Audit/Main.lean#L592)

All three rows use actual polynomial evaluations. The first ratio has both margins. The two shifts have the same moment rate. The final calculation recovers the optimizing share and rate for the shift by one.

- [`Collatz.Local.three_cubics`](lean/Collatz/Polynomial/Cubics.lean#L110) · [`Collatz.Local.cubic_limits`](lean/Collatz/Polynomial/Cubics.lean#L81) · [`Collatz.Local.cubic_simple`](lean/Collatz/Polynomial/Cubics.lean#L49)
- [`Collatz.Local.cubic_active`](lean/Collatz/Polynomial/Cubics.lean#L62) · [`Collatz.Local.cubic_regular`](lean/Collatz/Polynomial/Cubics.lean#L74)
- [`Collatz.Local.shifted_one`](lean/Collatz/Polynomial/Shifts.lean#L110) · [`Collatz.Local.shifted_two`](lean/Collatz/Polynomial/Shifts.lean#L119) · [`Collatz.Local.shifted_one_regular`](lean/Collatz/Polynomial/Shifts.lean#L128)
- [`Collatz.Local.shifted_two_regular`](lean/Collatz/Polynomial/Shifts.lean#L136) · [`Collatz.Local.shifted_improvement`](lean/Collatz/Polynomial/Shifts.lean#L160) · [`Collatz.Local.shifts_moment`](lean/Collatz/Polynomial/Shifts.lean#L175)
- [`Collatz.Local.two_shifts`](lean/Collatz/Polynomial/Consequences.lean#L73) · [`Collatz.Local.power_optimizer`](lean/Collatz/Polynomial/Consequences.lean#L45)
- [`Collatz.Local.threshold_power`](lean/Collatz/Polynomial/Shifts.lean#L152)

<a id="r8-7"></a>

### Corollary 8.7 · Natural boundary for polynomial starts

[`cor:poly-boundary`](paper/main.tex#L3068) · [Audit](lean/Audit/Main.lean#L622)

The strict inequalities are imposed only at admissible critical images. The admissible regular parameter and existence of the indicated frequencies are retained. The result gives the positive comparison required by Corollary 7.6, and the last two declarations specialize to $2X^3-3X^2$. The equality case in the rate criterion is excluded. Apply `strict_tracks` and `actual_nonnegative` to the transfer theorems in [7.6](#r7-6). Uniqueness of the ratio limit identifies the constant with $c_f$ from [8.1](#r8-1).

- [`Collatz.Local.strict_ratio`](lean/Collatz/Polynomial/Ratios.lean#L173)
- [`Collatz.Boundary.actual_nonnegative`](lean/Collatz/Boundary/Rays.lean#L114)
- [`Collatz.Boundary.strict_tracks`](lean/Collatz/Boundary/Transfer.lean#L154) · [`Collatz.Boundary.Tracks.uniform`](lean/Collatz/Boundary/Transfer.lean#L90) · [`Collatz.Boundary.Tracks.circle`](lean/Collatz/Boundary/Transfer.lean#L132)
- [`Collatz.Boundary.Tracks.cusp`](lean/Collatz/Boundary/Transfer.lean#L136)
- [`Collatz.Boundary.Tracks.holder`](lean/Collatz/Boundary/Rays.lean#L94) · [`Collatz.Boundary.Tracks.sharp`](lean/Collatz/Boundary/Rays.lean#L99)
- [`Collatz.Boundary.cubic_tracks`](lean/Collatz/Boundary/Transfer.lean#L162) · [`Collatz.Boundary.cubic_circle`](lean/Collatz/Boundary/Transfer.lean#L166)
