# Verification index

[Article](paper/main.pdf) · [Source](paper/main.tex) · [Build and checks](README.md#building-and-checking) · [Paper audit](lean/Audit/Main.lean) · [Definitions](lean/Audit/Definitions.lean) · [Closure and premises](lean/Audit/Closure.lean)

## Scope

This guide covers **44 numbered mathematical statements**. Each entry links the statement in the single TeX file, the corresponding audit commands and selected Lean declarations. The names below are relative to the namespace `Collatz.B2`. A group may include definitions, auxiliary results, a finite version and an asymptotic specialization. A label match checks navigation only. For the reusable results on mass, shifted convolution, survival, truncated energy and the full period, see [1.2](#r1-2), [3.4](#r3-4), [3.5](#r3-5), [10.1](#r10-1) and [10.2](#r10-2).

| Question | Lean entry point | External number theory |
| --- | --- | --- |
| Can one choose common band and margin thresholds? | [`records`](lean/Records/Synthesis.lean#L64) with [`MassStatement`](lean/Records/Synthesis.lean#L32), [`IntegerStatement`](lean/Records/Synthesis.lean#L20), [`ReserveStatement`](lean/Records/Synthesis.lean#L38) and [`EnergyStatement`](lean/Records/Synthesis.lean#L46) | Both inputs |
| How many records have a positive margin? | [`Band.critical_lower`](lean/Records/BandLower.lean#L91) and [`Band.band_mass`](lean/Records/BandMass.lean#L61) | None |
| What happens under weak survival? | [`Gaps.common_survival`](lean/Records/CommonSurvival.lean#L39) for all four bounds | None |
| Can a short competing history avoid a drift in the counts? | [`strong_drift`](lean/Records/Strong.lean#L22) | None |
| Is the error still proportional to the volume of the cell? | [`selection_V`](lean/Records/SelectionV.lean#L32), [`Band.observed_Aplus`](lean/Records/ProtectedLaw.lean#L20) and [`Tails.intercept_tail`](lean/Records/TailBound.lean#L75) | Both inputs |
| How does one count actual starts? | [`Starts.translated`](lean/Records/Translated.lean#L62), [`Starts.integer_law`](lean/Records/IntegerLaw.lean#L74), [`Starts.short_law`](lean/Records/ShortLaw.lean#L19) and [`Starts.actual_orbits`](lean/Records/Orbits.lean#L42) | Both inputs |
| What is known at fixed depth? | [`Starts.cylinder_discrepancy`](lean/Records/Density.lean#L63) and [`Starts.natural_density`](lean/Records/Density.lean#L88) | None |
| How is the energy coefficient evaluated? | [`Gaps.list_total`](lean/Records/ListCounts.lean#L109), [`Exact.evaluate`](lean/Records/Rational.lean#L54) and [`Exact.evaluate_cast`](lean/Records/Rational.lean#L101) | None |
| How do the two sums over one period compare? | [`Energy.whole_period`](lean/Records/OldStarts.lean#L72) and [`Energy.table_gain`](lean/Records/WholeTable.lean#L44) | None for the identity. Both for the asymptotic lower bounds |

The two inputs are [Schlickewei23](../fourier-rees/lean/Collatz/Subspace/External.lean) and [BLS](../fourier-rees/lean/Collatz/Separation/External.lean). See [external inputs](README.md#external-inputs) for the statements and sources. Only the reductions from them are proved here and in the predecessor projects. Existence of the alternatives for the competitor, the mass in the critical band, the tail estimates, the transfer to integers and the energy estimates are proved within the indicated scope. No residual event or independent-bit model for selected integers is assumed.

The [closure audit](lean/Audit/Closure.lean) checks the two input formulas by definitional equality. It also inspects the binders preceding the existential conclusion of 51 analytic theorems. Ten have no external inputs. The other 41 take precisely those two proof arguments in addition to any ordinary parameter hypotheses. This is complemented by reading the conclusions, including all nested implications and the definitions they refer to. The audit of logical axioms alone would miss an extra premise.

## Conventions and proof differences

* **Objects being counted.** The input string runs from time zero through $S-1$. It includes the first one. The odd bit at $S$ is used for integer lifts. The proof [`Gaps.list_pair`](lean/Records/GapLists.lean#L68) gives the two least representatives and their common lift parameter for every nonempty list of positive gaps. [`Gaps.mem_lists`](lean/Records/ListCounts.lean#L38) and [`Gaps.count_lists`](lean/Records/ListCounts.lean#L60) identify exactly which lists are counted and prove equality of counts under arbitrary input tests. [`Gaps.retained_list`](lean/Records/GapLists.lean#L114) and [`Gaps.margin_same`](lean/Records/ListCounts.lean#L87) prove independence of the realizing integer.
* **Scales.** The centered walk is measured in units of $\log 3$. The proof uses $(n+1)^{-3/2}$ and $\log^5 n/n^2$ in intermediate estimates. The factor $(n+1)^{-3/2}$ lies between $2^{-3/2}n^{-3/2}$ and $n^{-3/2}$ for $n\ge1$. The relative bound in [`Starts.err`](lean/Records/RelativeRate.lean#L23) uses $(\log n)^5/\sqrt n$, bounded by the displayed $e_n$ for $n\ge1$. Constants absorb fixed multiplicative changes. [`Energy.densityScale_eq`](lean/Records/Accumulated.lean#L79) identifies the exponential base.
* **Comparison of selection rules.** [`Examples.record_prefixes`](lean/Records/PrefixOrders.lean#L63) and [`Examples.gain_prefixes`](lean/Records/PrefixOrders.lean#L78) certify every nonempty expanding prefix in the two introductory examples. [`Examples.uniform_order`](lean/Records/EndpointOrder.lean#L121) compares the gain-first order with minimization of a start at all sufficiently large lifts of the same odd endpoint class. Its elementary threshold is only used at fixed depth.
* **Observations.** A list of cuts in Lean is in decreasing order. A [`Sides`](lean/Records/Fibre.lean#L21) test includes the open interior and lies inside the closed arc. The widths and separations are checked in [`Windows`](lean/Records/Windows.lean#L21). Different durations can use different arcs, endpoint conventions and observations. In the band estimate the product of the widths is common. The formal tests cover unsigned residues and translated arcs including wraparound. The replacement statement also allows signed integer displacements.
* **Two probability spaces.** The unconditioned bits for the comparison have slope $\log 2/\log 3$. In the application, [`Starts.Law`](lean/Records/FutureLaw.lean#L27) bounds actual counts for every prefix up to the stated precision, including the empty prefix. The fair product law with parameter $1/2$ is a comparison measure for the future bits. The height and those bits need not be independent. Conditional bounds are obtained after summing and dividing.
* **Durations and endpoints.** [`Starts.Request`](lean/Records/LastCut.lean#L21) uses real interval endpoints and natural residue representatives. The starting-point budget includes one forced bit. The varying requests in [`Starts.Budget`](lean/Records/Aggregate.lean#L20) each satisfy the same spacing condition over the whole band. [`Starts.unitWeight`](lean/Records/Aggregate.lean#L26) contains the factor $1/2$ for the forced bit. [`Starts.Outcomes`](lean/Records/Orbits.lean#L21) includes the descent bound with partial observation and its specialization to two observed bits per odd step. [`Starts.Outcomes.lifetime`](lean/Records/Orbits.lean#L76) also covers depths beyond the precision budget.
* **Exchanges and displacement.** The protected reserves enter the screen separately from the central block counts. The proof for enlarged orbits uses an auxiliary trajectory starting at $1/8$ in [Lemma 6.3](#r6-3) and [Proposition 8.9](#r8-9). The full signed [Lemma 7.1](#r7-1) keeps $n$ and $\ell$ in the sharp bound, while the counting proof uses the uniform majorant with $S$ and $n$. The replacement law in [Proposition 8.6](#r8-6) is evaluated on an enlarged set of strings.
* **Energy.** The layer sums are finite. [`Exact.evaluate`](lean/Records/Rational.lean#L54) takes a finite set of durations and returns a rational number. The identity [`Exact.evaluate_cast`](lean/Records/Rational.lean#L101) is proved for the set selected by the real band condition. This separates rational evaluation from deciding a comparison involving an arbitrary real tolerance. The exact full-period identity uses the old starts only. The comparison between consecutive totals also needs a bound for new representatives. This paper gives no limiting value for the normalized coefficient.

There is no formal claim of priority, no verification of a bibliography by Lean and no assertion about convergence of every individual Collatz orbit.

## The comparison estimate in Lean

Use $F$ for the [`actual`](lean/Records/Concrete.lean#L27) record, $G$ for the [`proxy`](lean/Records/Concrete.lean#L53), $E$ for the [`tests`](lean/Records/Orbit.lean#L49) and $w$ for their [`volume`](lean/Records/Peel.lean#L20). Here $\Pr$ is unconditioned Bernoulli mass of slope $\pi$. Write $\mathcal C(Q)=\Pr(Q\cap E)+w\Pr(Q)$. For a common matching family and one layout at the specified cuts, [`selection_V`](lean/Records/SelectionV.lean#L32) proves

$$
\begin{aligned}
 \mathcal C(G\setminus F)&\le 5(3^r+1)w/n^3,\\
 \mathcal C(F\triangle G)&\le Cw\log^5(n)/n^2,\\
 |\Pr(G\cap E)-w\Pr(G)|&\le Vw/n^8,\\
 |\Pr(F\cap E)-w\Pr(F)|&\le (C+V)w\log^5(n)/n^2.
\end{aligned}
$$

It also proves the last line with $F$ restricted by any orbit-invariant event. The order of choices is important. The matching and admissible precision come before the fixed duration tolerance $D$. For sufficiently large $n$, the barriers come before the duration and cuts. The layout precedes the choice of allowed endpoints, the margin and the additional observation. The comparison is invariant on the entire orbit. All conclusions refer to the same comparison.

### Finite costs

The bounds [`missed_linear`](lean/Records/MissedLaw.lean#L19) and [`reduction_V`](lean/Records/Reduction.lean#L27) have the following form. Write $\pi=\log2/\log3$, $r$ for the number of tests, $\nu$ for the minimum free-block length divided by $n$, and $p$ for the reserve length. Let $d_j=(1+j)^{-3/2}$, $R=B/\log3$, $W=U/\log3+1$, $y=n-S\pi$ and $C_*=72/(\pi(1-\pi))^3$. The explicit costs are

$$
\begin{aligned}
 I&=4r e^{-\nu n/1800},\qquad Q_8=w(2^r-1)C n^{-8},\\
 L&=A e^{-\kappa B}d_S+4e^{-p/1800}+\pi^k\\
 &\quad +(S+1) C_*^2(R+1)(R+W+1)^2(R+W+2)
       \big(2+\max(0,R+y)\big)d_J d_m .
\end{aligned}
$$

Here $k$ is the initial string length in Lemma 5.5. The constants $A,C,\kappa$ are supplied by the proofs. In particular [`miss_price`](lean/Records/Miss.lean#L21) proves the untested bound $L$ for the entire union of regular orbits meeting a missed record, with no Diophantine input. [`missed_linear`](lean/Records/MissedLaw.lean#L19) gives

$$
\mathcal C(F\setminus G)\le I+2wL+Q_8 .
$$

This right side has no event probabilities. The scale estimates below specialize these quantities in the two-sided proof. In particular, $J,m,p$ are linear in $n$, $k$ is logarithmic and $S\asymp n$. The last summand of $L$ then has order $O(n^{-2}\log^5(2+n))$.

Write $l$ for the time reserved for reading the past and $d=S-l$. Let $b_*,R_*$ bound the total short-piece length and the initial difference after clearing the powers of two. For a mismatch threshold $q$ and excess $g_0$ put

$$
\begin{aligned}
 N_0&=(l+1)(b_*+1)^2\big(2\cdot3^{b_*}(R_*+2)+1\big),\\
 \omega&=(1-\pi)/\pi,\quad \gamma=(2\pi-1)/4,\quad
 \xi=(1-\pi)e^\gamma+\pi e^{-\gamma},\\
 P&=I+2wL+Q_8+\mathcal C(\mathcal U)\\
 &\quad +(3^r+1)wN_0
       \big(\exp(\gamma(g_0+b_*)+q\log\xi)+\omega^{g_0}\big).
\end{aligned}
$$

For a single matching family, [`reduction_V`](lean/Records/Reduction.lean#L27) gives both

$$
\mathcal C(F\triangle G)\le P,\qquad
 |\Pr(F\cap E)-w\Pr(F)|\le Q_8+P.
$$

The extra $Q_8$ in the second bound pays for the proxy. The first one pays for the entire union of missed orbits. The candidate term retains $w$ after the second replacement. The proof constructs the cover from the actual events and uses no assumed equality of trace averages or assumed inclusion of a symmetric difference.

### Elimination of the residual event

For the related use of predictable disagreements and long runs of equal bits, see [Weaver, Section 6 and Appendix A](https://rstation.ai/problems/collatz/papers/187/v1). The state here is computed from a candidate and the independent input bits. In the equal-count case one has to restore the omitted prefix before cancellation. After sufficiently many mismatches a new terminal segment must still pass the digit tests after a change of count.

The event [`unsettled`](lean/Records/Critical.lean#L18) is the subset of $G\setminus F$ admitting a [`witness`](lean/Records/Concrete.lean#L57) with [`pending`](lean/Records/Cover.lean#L37) alignment. The witness retains the entire shortest veto, the chosen suffix of depth $k'$ and binary duration $D'$, and the omitted head. The cut $j$ is at an actual odd input with $\operatorname{oddCount}(X,j)+k'=n$. Put $a=1+(S-j-D')_+$ and $e=1+(j+D'-S)_+$. At least one of the following holds.

1. $j+a>l$.
2. $a+e>b_*$.
3. $|2^a Z-2^e T^jX|>R_*$, with $Z$ the starting point of the competing suffix.
4. The aligned process has fewer than $q$ mismatches and its count excess is below $g_0$.

[`four_cases`](lean/Records/Large.lean#L47) proves the union bound at the level of events. Any residual word either has a large shortening or has count $n$ and a flagged past. This implication allows multiple witnesses. [`settle`](lean/Records/Settle.lean#L19) then replaces $\mathcal C(\mathcal U)$ by

$$
(3^r+1)w(\mathcal L+\mathcal H),\qquad
 \begin{aligned}
 \mathcal L&=(S+1)^2(n+1)(2W_0+1)[2(1-\pi)]^{L_0},\\
 \mathcal H&=2(l+1)e^{-2a_*^2 l}+N_0(l+1)3^{b_*+q}\pi^b.
 \end{aligned}
$$

Here $L_0$ is the integer shortening threshold, $W_0\ge S e^B(1+n)^2/(3\varepsilon)+1/3$, $b$ is a trial length and $a_*$ is the walk deviation parameter. The finite conditions are in [`ShortBudget`](lean/Records/ShortShift.lean#L18) and [`finite_V`](lean/Records/Finite.lean#L27). The large-shift argument needs $L_0+f\le\alpha n/4$ and $[2(1-\pi)]^f\le w$. [`false_price`](lean/Records/Admissions.lean#L19) bounds $\mathcal C(G\setminus F)$ separately by the sum of this replacement and the candidate term in $P$.

* [`depth_offset`](lean/Records/ComparisonCost.lean#L85) follows from two intervals at the common endpoint. [`Windows.split_gap`](lean/Records/CutGap.lean#L127) keeps the full old prefix and [`shortening_linear`](lean/Records/Charges.lean#L62) sums over the duration, prefix time, count and signed differences. For smaller shifts [`short_data`](lean/Records/ShortShift.lean#L64) excludes cases 1–3.
* In case 4, [`few_hits`](lean/Records/QuietRun.lean#L82) gives an equal-bit run among $q$ disjoint trials. For equal running counts, [`no_balanced_run`](lean/Records/Diagonal.lean#L53) bounds the integral state difference by less than $2^b$ via the common remaining gain. Equality of the bits makes that difference divisible by $2^b$, forcing a meeting. [`protected_time`](lean/Records/ProtectedTime.lean#L20) propagates a meeting, including one at an even state, to the protected odd time, restores the omitted head of the full veto and cancels the common suffix. The drift argument uses the shorter interval in [`protected_cancel`](lean/Records/Cancel.lean#L60).
* For unequal counts, [`warning_bound`](lean/Records/RunLaw.lean#L93) freezes the past before each possible start and sums over all starts and states. [`short_warning`](lean/Records/Few.lean#L40) proves the resulting inclusion. This event depends only on the past. On its complement the new suffix is tested with a shifted preceding count. The proof [`displacement_linear`](lean/Records/Precision.lean#L94) allows an arbitrary integer displacement and a nonnegative excess fixed by that past. The covering argument [`shiftCover_of_meeting`](lean/Records/Competition.lean#L87) constructs precisely such data from a meeting.

### Geometry and thresholds

The entries of the cut list run from latest to earliest. [`Windows`](lean/Records/Windows.lean#L21) bounds both exponents by $Kn$, requires widths in $(0,1]$ and imposes spacing $\alpha n$ on the clipped cuts including the first gap. The last cut may exceed $S$. [`Layout.Room`](lean/Records/Uniform.lean#L20) places an actual block of length at least $\nu n$ before each cut and after all earlier cuts. [`Layout.Fixed`](lean/Records/Frame.lean#L19) requires the two reserves to be unchanged on every orbit. [`Layout.fixed_reserves`](lean/Records/Reserves.lean#L51) proves this directly for a layout with an initial and a final exterior of sufficient length. [`Windows.layout`](lean/Records/Placement.lean#L53) constructs a layout from the prescribed cuts and proves $r\alpha n\le S$. [`Scale.clocks`](lean/Records/ClockChoice.lean#L35) uses $m=\lfloor\alpha n/100\rfloor$, $J=\lfloor m/10\rfloor$, $l=\lfloor m/2\rfloor$, $p=\lfloor\alpha n/4\rfloor$ and $f=\lfloor\alpha n/8\rfloor$.

The reduction assumes $l\le\alpha n/2$, $|n\log3-S\log2|\le D$, $w\ge2^{-cn}$ and sufficiently large $n$. Its numerical conditions are

$$
0<m<n,\quad J\le m,\quad k\le S,\quad k+m\le n,\quad
 4(m+1)\le p,\quad S e^{-U}/3\le\varepsilon,\quad
 4\varepsilon<3^{-k}.
$$

Here $t,B,U\ge0$ and $\varepsilon>0$. The duration tolerance in this intermediate statement is measured in natural logarithms, so the final theorem calls it with $D\log 2$. With $\varepsilon=e^{-T_0}$ and $k=\lfloor T_0/(2\log 3)\rfloor$ these conditions hold for the scales in the paper and sufficiently large $n$. Lean chooses a logarithmic $k$ first with $\pi^k\le n^{-3}$ and then chooses $T_0$ to make $4 e^{-T_0}<3^{-k}$. The one-sided theorem needs only the actual layout and the numerical conditions, with arbitrary margin $t$.

[`Scale.Slow.exponential`](lean/Records/Growth.lean#L62) and [`Scale.Poly.fast`](lean/Records/GrowthBound.lean#L64) handle polynomial factors and exponential decay. [`Scale.initial`](lean/Records/InitialScales.lean#L37), [`Scale.trials`](lean/Records/Trials.lean#L106) and [`Scale.choose`](lean/Records/Parameters.lean#L134) prove the simultaneous numerical choices. With $x=\log n$, Lean uses $a_*=1/x^2$, $b=\lceil10n/x^2\rceil$ and logarithmic $q,g_0$. [`Scale.Good.mid`](lean/Records/MiddleScale.lean#L56) uses both inverse powers from the bridge estimates. [`Scale.tails`](lean/Records/PrecisionScale.lean#L48) chooses one sufficiently small cell exponent and [`Scale.Good.absorb`](lean/Records/Absorb.lean#L42) sums the costs. This is the logarithmic proof in Section 8.

### Exponential exceptional set in Lemma 8.3

[`strong_drift`](lean/Records/Strong.lean#L22) independently proves the stronger cube-root conclusion with no Diophantine inputs. Given any $\kappa>0$ and $0<\alpha\le1$, it supplies parameters satisfying the same numerical budgets as (V), constants $c_2,c_3>0$ and one event on the first $l=\lfloor m/2\rfloor$ bits with

$$
\Pr(\mathcal A)\le 3e^{-c_3 n^{1/3}} .
$$

Outside it, for every $n\le S\le3n$, every margin and every actual short-shift witness passing the screen, the first path's count by $l$ exceeds the discarded depth plus the competing count by at least $\lceil c_2n^{1/3}\rceil$. This is $v_l\le-c_2n^{1/3}$ in Section 8. The order of quantifiers puts $\mathcal A$ before all paths and all cut choices. The result concerns witnesses at a genuine odd cut with $r_0<L_0$, as in Corollary 7.3.

[`prefix_drift`](lean/Records/PrefixDrift.lean#L33) proves the deterministic implication and finite estimate. [`Scale.strong_diag`](lean/Records/CubeScale.lean#L54) uses $h=n^{1/3}$, $\delta_*=\alpha/5000$, $\sigma=\delta_*/100$, $a_*=\sigma/h$, $b=\lceil20\sigma h^2\rceil$ and $q=\lceil h\rceil$. The allowed walk height and the trial length have the same order. The inequality $4\log3<20\log2$ leaves room for all polynomial factors. [`Scale.cube_price`](lean/Records/CubePrice.lean#L85) absorbs the height, run and predictable drift tails, using the single polynomial bound supplied by [`Scale.choose_bounded`](lean/Records/Parameters.lean#L69).

## Statements in paper order

Section links lead to the first item. [1](#r1-1) · [2](#r2-1) · [3](#r3-1) · [4](#r4-1) · [5](#r5-1) · [6](#r6-1) · [7](#r7-1) · [8](#r8-1) · [9](#r9-1) · [10](#r10-1)

## 1 · A record and the next parity word

<a id="r1-1"></a>

### Theorem 1.1 · Translated integer law

[`thm:integer`](paper/main.tex#L164) · [Audit](lean/Audit/Main.lean#L8)

`records` uses one pair of thresholds for all four introductory theorems and the truncated energy law. A request has real endpoints, a natural ternary residue and a decreasing list of digit windows. One stopping bit is charged in addition to the requested future. The direct theorem `Starts.translated` states the relative error with the main term in the denominator and counts lists of positive gaps. It includes positivity, the exact factor for the future word and the height bound as a quotient of cardinalities. The short-interval specialization keeps the saving in the interval length as a real parameter. The fixed-depth density calculation is independent of both external results. Its discrepancy bound allows a translation varying with the length of the interval.

[`records`](lean/Records/Synthesis.lean#L64) · [`IntegerStatement`](lean/Records/Synthesis.lean#L20) · [`Starts.Request`](lean/Records/LastCut.lean#L21) · [`Starts.Request.Valid`](lean/Records/IntervalBudget.lean#L22) · [`Starts.Request.need`](lean/Records/IntervalBudget.lean#L30) · [`Starts.Request.price`](lean/Records/IntervalBudget.lean#L29) · [`Starts.mem_sample`](lean/Records/IntegerLaw.lean#L70) · [`Starts.integer_law`](lean/Records/IntegerLaw.lean#L74) · [`Starts.Law`](lean/Records/FutureLaw.lean#L27) · [`Starts.Law.conditional`](lean/Records/FutureLaw.lean#L75) · [`Starts.short_law`](lean/Records/ShortLaw.lean#L19) · [`Starts.Law.relative`](lean/Records/Short.lean#L22) · [`Starts.cylinder_discrepancy`](lean/Records/Density.lean#L63) · [`Starts.natural_density`](lean/Records/Density.lean#L88) · [`Starts.cylinder_limit`](lean/Records/Density.lean#L69) · [`Starts.mainTerm`](lean/Records/Translated.lean#L24) · [`Starts.mainTerm_eq`](lean/Records/Translated.lean#L29) · [`Starts.err_article`](lean/Records/Translated.lean#L35) · [`Starts.Law.full_string`](lean/Records/Translated.lean#L42) · [`Starts.translated`](lean/Records/Translated.lean#L62)

<a id="r1-2"></a>

### Theorem 1.2 · Record mass

[`thm:band`](paper/main.tex#L181) · [Audit](lean/Audit/Main.lean#L50)

The witness for the lower bound is chosen before the margin. The upper bound holds at each duration. The formal statement also admits negative thresholds, which impose no further restriction on a strict record. The word and natural-density scales use the same bridge factor.

[`MassStatement`](lean/Records/Synthesis.lean#L32) · [`Band.slots`](lean/Records/BandScale.lean#L22) · [`Band.mass`](lean/Records/BandScale.lean#L56) · [`Band.density`](lean/Records/BandScale.lean#L57) · [`Band.Bounds`](lean/Records/BandMass.lean#L54) · [`Band.band_mass`](lean/Records/BandMass.lean#L61) · [`Band.critical_lower`](lean/Records/BandLower.lean#L91) · [`entropy_identity`](lean/Records/CountV.lean#L38) · [`Energy.theta_lt`](lean/Records/Accumulated.lean#L70) · [`Energy.lambda_lt`](lean/Records/Accumulated.lean#L76) · [`Energy.densityScale_eq`](lean/Records/Accumulated.lean#L79)

<a id="r1-3"></a>

### Theorem 1.3 · Stability of the first and last bits

[`thm:reserve`](paper/main.tex#L229) · [Audit](lean/Audit/Main.lean#L74)

The observation can depend jointly on the duration and the two boundary strings. The cells may vary with duration. The sum of absolute errors occurs inside `Matched`. The last estimate bounds the change of probability for every event, the supremum convention for total variation. It includes positivity of the conditioning mass.

[`ReserveStatement`](lean/Records/Synthesis.lean#L38) · [`Band.observed_Aplus`](lean/Records/ProtectedLaw.lean#L20) · [`Band.Event`](lean/Records/ProtectedLaw.lean#L48) · [`Band.readEnds`](lean/Records/ProtectedLaw.lean#L50) · [`Band.band_digits`](lean/Records/BandDigits.lean#L43) · [`Band.Matched`](lean/Records/BandDigits.lean#L35) · [`Band.Matched.cell`](lean/Records/ReserveTV.lean#L41) · [`Band.Matched.total`](lean/Records/ReserveTV.lean#L46) · [`Band.Matched.variation`](lean/Records/ReserveTV.lean#L69)

<a id="r1-4"></a>

### Theorem 1.4 · Remaining lifetime and descent

[`thm:orbits`](paper/main.tex#L250) · [Audit](lean/Audit/Main.lean#L94)

The sample contains actual integers. Prefix inheritance identifies the unrestricted later event with the event at the first queried depth. The exponent uses the smaller of that depth increase and the available precision including the forced one. Descent compares to the original start, with all odd times in the stated range. The binomial bound allows all unobserved bits to be ones. The version using two full bits per step is also proved.

[`IntegerStatement`](lean/Records/Synthesis.lean#L20) · [`Starts.Outcomes`](lean/Records/Orbits.lean#L21) · [`Starts.actual_orbits`](lean/Records/Orbits.lean#L42) · [`Starts.remain`](lean/Records/Lifespan.lean#L20) · [`Starts.later_eq`](lean/Records/Orbits.lean#L66) · [`Starts.Law.lifespan`](lean/Records/Lifespan.lean#L77) · [`Starts.lifeRate_pos`](lean/Records/Lifespan.lean#L26) · [`Starts.Outcomes.lifetime`](lean/Records/Orbits.lean#L76) · [`Starts.failures`](lean/Records/Descent.lean#L22) · [`Starts.completion_tail`](lean/Records/Fast.lean#L90) · [`Starts.Law.fast_partial`](lean/Records/Fast.lean#L122) · [`Starts.Law.drop_partial`](lean/Records/DropOne.lean#L93) · [`Starts.bitRate_pos`](lean/Records/Descent.lean#L118) · [`Starts.Law.descent_bits`](lean/Records/Descent.lean#L123) · [`Starts.Law.descent`](lean/Records/Descent.lean#L66) · [`Starts.translated`](lean/Records/Translated.lean#L62)

## 2 · Inverse histories and the two clocks

<a id="r2-1"></a>

### Lemma 2.1 · Realizations and endpoints

[`lem:code`](paper/main.tex#L413) · [Audit](lean/Audit/Main.lean#L128)

Parity coding in the preceding paper gives the bijection on all binary strings. `starts_iff` is stated after multiplication by the odd unit, and `ends_iff` uses the actual accelerated iterate. `paired` uses the same nonnegative lifting parameter for both congruences. The normalized sum begins at time zero and omits the last odd time.

[`realize`](lean/Records/Numerator.lean#L57) · [`num_bits`](lean/Records/Numerator.lean#L40) · [`num_append`](lean/Records/Numerator.lean#L73) · [`num_injective`](lean/Records/Numerator.lean#L91) · [`Path.encode`](lean/Records/Coding.lean#L52) · [`schedule_path`](lean/Records/Coding.lean#L20) · [`Gaps.word_class`](lean/Records/OddClasses.lean#L69) · [`Gaps.starts_iff`](lean/Records/OddClasses.lean#L42) · [`Gaps.ends_iff`](lean/Records/OddClasses.lean#L54) · [`Gaps.paired`](lean/Records/OddClasses.lean#L25) · [`Gaps.normalized_sum`](lean/Records/GapIdentity.lean#L28) · [`Gaps.intercept_formula`](lean/Records/GapIdentity.lean#L37) · [`Gaps.entry`](lean/Records/GapLists.lean#L23) · [`Gaps.list_spec`](lean/Records/GapLists.lean#L54) · [`Gaps.list_pair`](lean/Records/GapLists.lean#L68) · [`Gaps.same_list`](lean/Records/GapLists.lean#L88) · [`Path.retarget`](lean/Records/EndpointOrder.lean#L19)

<a id="r2-2"></a>

### Lemma 2.2 · The finite recursion

[`lem:bell`](paper/main.tex#L453) · [Audit](lean/Audit/Main.lean#L164)

At the successor depth the finite maximum includes index zero for the empty history. Attainment and domination apply to every odd endpoint and every legal path. The time-dependent logarithmic correction is proved by a telescoping identity along the path.

[`Path`](lean/Records/History.lean#L22) · [`table`](lean/Records/Bellman.lean#L27) · [`legal_step`](lean/Records/Bellman.lean#L34) · [`short_step`](lean/Records/Bellman.lean#L53) · [`Path.intercept`](lean/Records/History.lean#L64) · [`table_floor`](lean/Records/Bellman.lean#L69) · [`table_attains`](lean/Records/Bellman.lean#L78) · [`big_gap`](lean/Records/Bellman.lean#L93) · [`Path.le_table`](lean/Records/Bellman.lean#L105) · [`table_period`](lean/Records/Period.lean#L28) · [`Energy.accumulated_eq`](lean/Records/Accumulated.lean#L44) · [`Energy.best`](lean/Records/Accumulated.lean#L48)

<a id="r2-3"></a>

### Definition 2.3 · Intercept record

[`def:record`](paper/main.tex#L473) · [Audit](lean/Audit/Main.lean#L190)

For a path of positive depth the absence of a veto is equivalent to the strict record test, including its weak margin inequality. At threshold zero a shorter tie still gives a veto. The parameter of the shortcut string is its duration. The set of positive lists is characterized by existence of any realizing integer. Its cardinality agrees with the bit count after every test on the input string.

[`Record`](lean/Records/Bellman.lean#L121) · [`Veto`](lean/Records/History.lean#L79) · [`Wins`](lean/Records/History.lean#L82) · [`record_iff`](lean/Records/Bellman.lean#L124) · [`SameGaps.table_eq`](lean/Records/Period.lean#L58) · [`actual`](lean/Records/Concrete.lean#L27) · [`Starts.retained`](lean/Records/ActualClock.lean#L25) · [`Energy.margin`](lean/Records/Margin.lean#L20) · [`Energy.threshold`](lean/Records/Margin.lean#L47) · [`Gaps.retained_list`](lean/Records/GapLists.lean#L114) · [`Gaps.lists`](lean/Records/ListCounts.lean#L25) · [`Gaps.mem_lists`](lean/Records/ListCounts.lean#L38) · [`Gaps.count_lists`](lean/Records/ListCounts.lean#L60) · [`Gaps.list_number`](lean/Records/ListCounts.lean#L83) · [`Gaps.margin_same`](lean/Records/ListCounts.lean#L87)

<a id="r2-4"></a>

### Lemma 2.4 · Uniqueness and inheritance

[`lem:prefix`](paper/main.tex#L483) · [Audit](lean/Audit/Main.lean#L222)

Oddness of the numerator fixes the duration before the comparison of words. A competing prefix can be extended by exactly the same suffix. The bounds on margin are available both on histories and on actual integer starts.

[`Path.unique`](lean/Records/Coding.lean#L96) · [`Wins.prefix`](lean/Records/History.lean#L91) · [`Starts.retained_prefix`](lean/Records/ActualClock.lean#L89) · [`record_floor`](lean/Records/Bellman.lean#L144) · [`margin_le`](lean/Records/Bellman.lean#L151) · [`Energy.margin_le_third`](lean/Records/Margin.lean#L37) · [`Energy.margin_prefix`](lean/Records/Margin.lean#L57) · [`actual_live`](lean/Records/RecordFlow.lean#L66)

<a id="r2-5"></a>

### Example 2.5 · A loss at equal depth

[`ex:equal`](paper/main.tex#L517) · [Audit](lean/Audit/Main.lean#L240)

The numerical certificates include a rival of equal depth and give all the quoted table entries as exact equalities. Inheritance proves the earlier prefix records. The introductory examples also have proofs of expansion and of the comparisons at every nonempty prefix. The minimum-start criterion holds for all odd lifts of the endpoint class beyond the explicit threshold in Section 2. Competitors can have any depth up to the reference depth, with no upper bound on the last gap.

[`Examples.equal_depth`](lean/Records/Counterexamples.lean#L49) · [`Examples.record_only`](lean/Records/Counterexamples.lean#L23) · [`Examples.gain_only`](lean/Records/Counterexamples.lean#L34) · [`Examples.exact_path`](lean/Records/ExactPath.lean#L51) · [`Examples.path_bound`](lean/Records/Cap.lean#L26) · [`Examples.FirstGain`](lean/Records/Counterexamples.lean#L20) · [`Examples.FirstGain.before`](lean/Records/PrefixOrders.lean#L23) · [`Examples.FirstGain.change`](lean/Records/EndpointOrder.lean#L34) · [`Examples.FirstGain.inherit`](lean/Records/PrefixOrders.lean#L41) · [`Examples.record_prefixes`](lean/Records/PrefixOrders.lean#L63) · [`Examples.gain_prefixes`](lean/Records/PrefixOrders.lean#L78) · [`Examples.large_endpoint`](lean/Records/EndpointOrder.lean#L80) · [`Examples.uniform_order`](lean/Records/EndpointOrder.lean#L121) · [`Examples.H10_461551`](lean/Records/Values.lean#L21) · [`Examples.H11_461551`](lean/Records/Values.lean#L27) · [`Examples.H11_692327`](lean/Records/Values.lean#L33) · [`Examples.H12_692327`](lean/Records/Values.lean#L39) · [`Examples.H6_581`](lean/Records/Values.lean#L45) · [`Examples.H7_581`](lean/Records/Values.lean#L51) · [`Examples.H9_92495`](lean/Records/Values.lean#L57)

## 3 · Critical bridges with a lower barrier on the intercept

<a id="r3-1"></a>

### Lemma 3.1 · Local ballot estimates

[`lem:plain`](paper/main.tex#L609) · [Audit](lean/Audit/Main.lean#L282)

The fixed-endpoint theorem is from the earlier ballot proof. The two clock conversions are separate. In gap time we disintegrate the geometric law by the excess duration, compare each slice with unconditioned binary mass and count the possible terminal heights. The formal geometric law is indexed by a positive number of gaps. The empty word gives the zero-step case directly.

[`bridge_bounds`](lean/Records/Bridges.lean#L50) · [`unit_cost`](lean/Records/Crossing.lean#L62) · [`Gaps.bit_ballot`](lean/Records/BallotUnits.lean#L59) · [`Gaps.prob_slices`](lean/Records/GeometricBallot.lean#L24) · [`Gaps.geometric_ballot`](lean/Records/GeometricBallot.lean#L63) · [`Gaps.sample_eq`](lean/Records/GapSample.lean#L48)

<a id="r3-2"></a>

### Lemma 3.2 · Intercept at a first crossing

[`lem:visit`](paper/main.tex#L651) · [Audit](lean/Audit/Main.lean#L296)

The cost of a first passage is estimated after splitting at each contributing one. The nonnegative sum over visits is controlled by a convergent series and the discrete bridge convolution.

[`drop_cost`](lean/Records/Crossing.lean#L96) · [`convolution`](lean/Records/Crossing.lean#L117) · [`flow_expansion`](lean/Records/Flow.lean#L112) · [`visit_bound`](lean/Records/Occupation.lean#L131) · [`first_moment`](lean/Records/First.lean#L31)

<a id="r3-3"></a>

### Lemma 3.3 · Contraction at a crossing

[`lem:contraction`](paper/main.tex#L692) · [Audit](lean/Audit/Main.lean#L308)

The reserve is a constant plus the incoming intercept. The all-zero cylinder supplies a definite loss, including when the horizon is too short for the first possible crossing. The pointwise estimate and the bound on the total mass are separate conclusions.

[`choose_reset`](lean/Records/Kernel.lean#L44) · [`toll_sum`](lean/Records/Kernel.lean#L84) · [`contract`](lean/Records/Kernel.lean#L96) · [`toll_decay`](lean/Records/Kernel.lean#L121)

<a id="r3-4"></a>

### Lemma 3.4 · A shifted convolution bound

[`lem:renewal`](paper/main.tex#L726) · [Audit](lean/Audit/Main.lean#L318)

The shift controls terms with a short remaining time, uniformly in the initial intercept and horizon. `shift_weight` gives a contraction factor $d$ in $(0,1)$. The standalone `shifted_convolution` takes $\delta=\max(d,\gamma)$ and returns $\gamma\le\delta<1$ explicitly. The construction in `gauge_exists` uses the same maximum for its two bounds. For the crossing kernel take $P=\Phi(h)$, $T(0)=0$ and $T(j)=p_j(h)$ for $j>0$. The lemma also applies to any nonnegative sequence satisfying the same mass and pointwise bounds.

[`choose_ratio`](lean/Records/Shift.lean#L31) · [`right_choice`](lean/Records/Shift.lean#L20) · [`decay_ratio`](lean/Records/Shift.lean#L26) · [`tail_decay`](lean/Records/Shift.lean#L57) · [`shift_weight`](lean/Records/Shift.lean#L64) · [`shifted_convolution`](lean/Records/CommonSurvival.lean#L20) · [`gauge_exists`](lean/Records/Gauge.lean#L35)

<a id="r3-5"></a>

### Theorem 3.5 · Weak survival

[`lem:weak`](paper/main.tex#L751) · [Audit](lean/Audit/Main.lean#L334)

The proof first fixes a gauge, including a crossing level and the contraction constants. Induction gives an exact-height bound with signed terminal height and depth. Summing on a bounded window and rescaling give the displayed estimate in natural logarithms. The joint theorem quantifies one exponent before the exact bound, the window bound and both corollaries.

[`gauge_exists`](lean/Records/Gauge.lean#L35) · [`Gauge.survival`](lean/Records/Weak.lean#L81) · [`weak_endpoint`](lean/Records/Weak.lean#L125) · [`weak_window`](lean/Records/WindowSurvival.lean#L92) · [`weak_survival`](lean/Records/WindowSurvival.lean#L120) · [`Gauge.endpoint`](lean/Records/Weak.lean#L111) · [`Gauge.window`](lean/Records/WindowSurvival.lean#L43) · [`Gauge.walk_window`](lean/Records/WindowSurvival.lean#L99) · [`Gaps.common_survival`](lean/Records/CommonSurvival.lean#L39)

<a id="r3-6"></a>

### Corollary 3.6 · A minimum before the horizon

[`cor:deep`](paper/main.tex#L800) · [Audit](lean/Audit/Main.lean#L354)

The witness may occur at time zero. Survival is required only up to that witness. The joint theorem gives the bound with the same exponent as the window estimate in natural logarithms. The unscaled version works directly with the centered count.

[`Gauge.free_bound`](lean/Records/Deep.lean#L41) · [`deep_tail`](lean/Records/Deep.lean#L21) · [`deep_survival`](lean/Records/Deep.lean#L91) · [`Gauge.deep_bound`](lean/Records/Deep.lean#L79) · [`Gaps.common_survival`](lean/Records/CommonSurvival.lean#L39)

<a id="r3-7"></a>

### Corollary 3.7 · Geometric gaps

[`cor:weak-gap`](paper/main.tex#L817) · [Audit](lean/Audit/Main.lean#L366)

The formal gap law uses a normalized mixture over positive compositions. A separate equality identifies each restricted mass with the input-bit mass. Every positive bit time inherits the bound from the next odd time.

[`Gaps.gapWeak`](lean/Records/GapSurvival.lean#L22) · [`Gaps.live_gap`](lean/Records/GapSurvival.lean#L41) · [`Gaps.read_live`](lean/Records/GapSurvival.lean#L75) · [`Gaps.geometric_survival`](lean/Records/GapLaw.lean#L51) · [`Gaps.geometric_records`](lean/Records/GapLaw.lean#L59) · [`Gaps.gap_bound`](lean/Records/GapLaw.lean#L32) · [`Gaps.common_survival`](lean/Records/CommonSurvival.lean#L39)

## 4 · Positive record mass in a fixed band

<a id="r4-1"></a>

### Lemma 4.1 · Discounted visits

[`lem:visits`](paper/main.tex#L856) · [Audit](lean/Audit/Main.lean#L382)

The first estimate uses one specified cut. The central sum combines the two endpoint weights. The occupation potential then dominates the affine term after division by the gain.

[`Band.one_bin`](lean/Records/BridgeWeight.lean#L79) · [`Band.bridge_visit`](lean/Records/BridgeWeight.lean#L130) · [`Band.central_sum`](lean/Records/CentralSum.lean#L45) · [`Band.pot_cost`](lean/Records/Potential.lean#L36) · [`Band.flow_bound`](lean/Records/Potential.lean#L69)

<a id="r4-2"></a>

### Lemma 4.2 · Cost of a rival at one cut

[`lem:band-rival`](paper/main.tex#L898) · [Audit](lean/Audit/Main.lean#L394)

The formal covering argument allows a competing binary segment at the cut. Its count is fixed by the prefix and endpoint. The integral displacement and the new segment recover the old suffix. The comparison of probability masses is an equality before summing over displacements.

[`Band.rival`](lean/Records/BandTransport.lean#L25) · [`Band.shift_length`](lean/Records/BandShift.lean#L42) · [`Band.shift_range`](lean/Records/BandShift.lean#L54) · [`Band.shift_floor`](lean/Records/BandShift.lean#L121) · [`Band.shift_displacement`](lean/Records/BandShift.lean#L143) · [`Band.rival_image`](lean/Records/BandTransport.lean#L69) · [`Band.rival_mass`](lean/Records/BandCost.lean#L55) · [`Band.threat_mass`](lean/Records/BandCost.lean#L99) · [`Band.threats_mass`](lean/Records/BandCost.lean#L129)

<a id="r4-3"></a>

### Lemma 4.3 · Separation of the two tables

[`lem:band-gap`](paper/main.tex#L968) · [Audit](lean/Audit/Main.lean#L414)

The two cost bounds are chosen before the bridge height. The induction on competing depth is followed by a finite covering of the clean bridges. Its code includes the winning prefix, a tail with its length and a quotient of the original numerator. The summable tail is discarded before selecting one duration.

[`Band.pinned_lower`](lean/Records/Clean.lean#L30) · [`Band.budgets_exist`](lean/Records/Clean.lean#L89) · [`Band.clean_mass`](lean/Records/Clean.lean#L106) · [`Band.path_budget`](lean/Records/TableBound.lean#L71) · [`Band.table_budget`](lean/Records/TableBound.lean#L95) · [`Band.jump`](lean/Records/Election.lean#L21) · [`Band.take_prefix`](lean/Records/Election.lean#L100) · [`Band.clean_code`](lean/Records/BandCode.lean#L86) · [`Band.represented_cost`](lean/Records/CodeCost.lean#L78) · [`Band.tail_exists`](lean/Records/BandPick.lean#L30) · [`Band.pick`](lean/Records/BandPick.lean#L85) · [`Band.critical_lower`](lean/Records/BandLower.lean#L91)

## 5 · Conditional estimates for internal blocks

<a id="r5-1"></a>

### Lemma 5.1 · The group law

[`lem:group`](paper/main.tex#L1055) · [Audit](lean/Audit/Main.lean#L440)

The group is specified by a template. The recursive product law fixes the exterior and draws a uniform constant-count word on each internal block. The factorization holds for every real test function. The binomial tail bound is obtained under the original product law.

[`Groups.agree`](lean/Records/GroupMeasure.lean#L21) · [`Groups.groupMass`](lean/Records/GroupMeasure.lean#L36) · [`Groups.conditionalWord`](lean/Records/GroupMeasure.lean#L26) · [`Groups.group_factor`](lean/Records/GroupMeasure.lean#L49) · [`Groups.group_probability`](lean/Records/GroupMeasure.lean#L77) · [`Groups.group_positive`](lean/Records/GroupMeasure.lean#L81) · [`Groups.slice_mean`](lean/Records/WordSamples.lean#L40) · [`off_center`](lean/Records/Irregular.lean#L24) · [`Layout.irregular`](lean/Records/Irregular.lean#L39)

<a id="r5-2"></a>

### Lemma 5.2 · Rotation at a cut

[`lem:coordinates`](paper/main.tex#L1116) · [Audit](lean/Audit/Main.lean#L460)

The rotation is tracked together with the exterior power of three. The state in Lean uses a natural representative of the additive shift. A signed shift can first be reduced modulo the largest power of two, which preserves every smaller residue. The signed version used in the replacement argument has its own residue identity.

[`num_append`](lean/Records/Numerator.lean#L73) · [`peel_identity`](lean/Records/Peel.lean#L74) · [`before_tail`](lean/Records/Peel.lean#L81) · [`checks_append`](lean/Records/Joint.lean#L24) · [`checks_old`](lean/Records/Joint.lean#L31) · [`slice_law`](lean/Records/Fibre.lean#L122)

<a id="r5-3"></a>

### Lemma 5.3 · Joint estimate in a group

[`lem:ordered`](paper/main.tex#L1143) · [Audit](lean/Audit/Main.lean#L474)

The product of the one-block error factors is kept through the induction. For a signed observation function we use $|f|\le1$ before factoring the expectation of this product. There is no independence requirement on $f$ and the errors. Lean uses a function constant on the observation classes. A function specified only on one group can be extended by zero to other groups. The constant exterior translation and the number of later ones are free parameters.

[`choose_fibres`](lean/Records/Fibre.lean#L45) · [`Groups.signed_slice`](lean/Records/SignedSlice.lean#L70) · [`Groups.visible`](lean/Records/SignedGroup.lean#L65) · [`Groups.controlled`](lean/Records/GroupTail.lean#L22) · [`Groups.cost`](lean/Records/SignedGroup.lean#L50) · [`Groups.signed_group`](lean/Records/SignedGroup.lean#L68) · [`Groups.conditional_groups`](lean/Records/GroupLaw.lean#L34) · [`free_at_large`](lean/Records/Block.lean#L53)

<a id="r5-4"></a>

### Theorem 5.4 · A common matching for all selections

[`thm:groups`](paper/main.tex#L1183) · [Audit](lean/Audit/Main.lean#L492)

There is a single family of matchings before the quantifiers over layouts, endpoint conventions and selections. The indicator induction on unconditioned bits has a factor depending exponentially on the number of cuts, which is bounded for fixed spacing.

[`Layout.same`](lean/Records/Layout.lean#L57) · [`Layout.Accepts`](lean/Records/Layout.lean#L63) · [`Layout.Room`](lean/Records/Uniform.lean#L20) · [`Layout.law`](lean/Records/Layout.lean#L112) · [`grouped_linear`](lean/Records/Uniform.lean#L108) · [`Layout.irregular_charge`](lean/Records/Irregular.lean#L75) · [`orbit_linear`](lean/Records/SelectionBound.lean#L35) · [`critical_linear`](lean/Records/Critical.lean#L30)

<a id="r5-5"></a>

### Lemma 5.5 · A thin interval at a table value

[`lem:thin`](paper/main.tex#L1246) · [Audit](lean/Audit/Main.lean#L510)

After fixing the suffix the table entry is constant. The spacing test is for a closed interval, so one must keep the strict inequality on the interval length. The proof charges the mass of at most one initial bit string.

[`normalized_append`](lean/Records/Thin.lean#L24) · [`suffix_table`](lean/Records/Thin.lean#L38) · [`prefix_order`](lean/Records/Thin.lean#L58) · [`thin_unique`](lean/Records/Thin.lean#L76) · [`single_prefix`](lean/Records/Thin.lean#L89) · [`thin_bound`](lean/Records/Thin.lean#L104)

## 6 · An invariant comparison event

<a id="r6-1"></a>

### Theorem 6.1 · Selection in a prescribed cell

[`thm:V`](paper/main.tex#L1283) · [Audit](lean/Audit/Main.lean#L524)

The finite theorem exposes all costs, including the part accepted in error. The asymptotic result supplies the scales and the matching before the event, endpoints and margin. It bounds the two terms of (V) together. The false-positive contribution has the stronger order w/n³. The swap in the section is checked separately.

[`selection_V`](lean/Records/SelectionV.lean#L32) · [`finite_V`](lean/Records/Finite.lean#L27) · [`reduction_V`](lean/Records/Reduction.lean#L27) · [`Scale.clocks`](lean/Records/ClockChoice.lean#L35) · [`Windows.layout`](lean/Records/Placement.lean#L53) · [`Scale.Good`](lean/Records/Parameters.lean#L35) · [`Scale.choose`](lean/Records/Parameters.lean#L134) · [`Scale.Good.absorb`](lean/Records/Absorb.lean#L42) · [`Examples.switch`](lean/Records/Counterexamples.lean#L67) · [`false_price`](lean/Records/Admissions.lean#L19) · [`settle`](lean/Records/Settle.lean#L19) · [`residual_windows`](lean/Records/Windows.lean#L101) · [`residual_linear`](lean/Records/Residual.lean#L56) · [`selection_linear`](lean/Records/Selection.lean#L53) · [`Examples.H2_29`](lean/Records/Values.lean#L63) · [`Examples.H3_29`](lean/Records/Values.lean#L69)

<a id="r6-2"></a>

### Definition 6.2 · The comparison event

[`def:proxy`](paper/main.tex#L1356) · [Audit](lean/Audit/Main.lean#L558)

`Layout.regular` checks the central counts in the free blocks. `reserves` checks the two exterior counts in `screen`. Together these impose the paper's regularity conditions, with the first bit and total count imposed separately by the prefix record and the count test. The code quantifies over all members of the orbit. `proxy_iff` reduces this to one representative and simultaneous barriers. The first test uses the odd point after the initial gaps and the third uses the endpoint of the whole realization. The boundary expression in Lean is multiplied by the gain.

[`screen`](lean/Records/Concrete.lean#L48) · [`proxy`](lean/Records/Concrete.lean#L53) · [`Layout.core`](lean/Records/Orbit.lean#L20) · [`Layout.Fixed`](lean/Records/Frame.lean#L19) · [`Layout.moves`](lean/Records/Motion.lean#L109) · [`moves.live`](lean/Records/Propagation.lean#L69) · [`moves.level_le`](lean/Records/Propagation.lean#L29) · [`early_record`](lean/Records/FirstRecord.lean#L53) · [`boundary_fixed`](lean/Records/Boundary.lean#L123) · [`proxy_iff`](lean/Records/Representative.lean#L18) · [`truncation`](lean/Records/Truncate.lean#L30) · [`Layout.regular`](lean/Records/Layout.lean#L52) · [`reserves`](lean/Records/Concrete.lean#L41) · [`barriers`](lean/Records/Concrete.lean#L44)

<a id="r6-3"></a>

### Lemma 6.3 · Missed records

[`lem:miss`](paper/main.tex#L1376) · [Audit](lean/Audit/Main.lean#L588)

The paper compares zero-initialized intercepts at corresponding gap endpoints. Lean compares the flows at shortcut times with equal running counts, using $h_x(i;0)\le2h_y(i;1/8)$. At a cut inside a pair the one-step update then gives survival at level $1/16$ from initial value $1/8$ on the enlarged orbit. The actual record still starts at zero. The general initial value in Theorem 3.5 changes only the constant. After the global lower barrier, the middle visit and the thin interval have been estimated, the invariant block estimate gives the tested bound.

[`orbit_cover`](lean/Records/Orbit.lean#L80) · [`orbit_live`](lean/Records/Global.lean#L25) · [`global_bound`](lean/Records/Global.lean#L40) · [`middle_bound`](lean/Records/Middle.lean#L122) · [`thin_cover`](lean/Records/Frame.lean#L23) · [`miss_price`](lean/Records/Miss.lean#L21) · [`missed_linear`](lean/Records/MissedLaw.lean#L19) · [`moves.flow_complete`](lean/Records/Propagation.lean#L41) · [`moves.live`](lean/Records/Propagation.lean#L69)

<a id="r6-4"></a>

### Lemma 6.4 · A suffix with sufficient gain

[`lem:veto`](paper/main.tex#L1442) · [Audit](lean/Audit/Main.lean#L608)

The witness keeps the full shortest veto, the deleted head and the suffix. Only the full path has a minimality assertion. The non-strict test on a shorter history survives at margin zero.

[`Veto`](lean/Records/History.lean#L79) · [`Path.split_first`](lean/Records/Veto.lean#L15) · [`telescope`](lean/Records/Veto.lean#L39) · [`large_suffix`](lean/Records/Veto.lean#L46) · [`shortest_suffix`](lean/Records/Veto.lean#L78) · [`witness`](lean/Records/Concrete.lean#L57) · [`false_positive`](lean/Records/Concrete.lean#L67)

## 7 · Replacing histories of equal depth

<a id="r7-1"></a>

### Lemma 7.1 · The first displacement

[`lem:offset`](paper/main.tex#L1491) · [Audit](lean/Audit/Main.lean#L624)

`first_displacement` gives the gain ratio, both expressions for the displacement, the numerator identity, the sharp absolute bound and recovery of the original word. Its $i,s,D$ are the durations of $P,V,D_1$. It uses $r_0=s-D$ in $\mathbb Z$, $\ell=n-k$ and $\beta_\ell=\varepsilon/(1+\ell)^2$ with $\varepsilon=e^{-T_0}$. The powers of two in the signed identities are evaluated in $\mathbb R$, so no integrality of $\Delta$ is required. `input_total` and `barrier_cost_count` charge exactly $n$ odd inputs. `depth_offset_fine` retains $n e^B/(3\beta_\ell)+1/3$ by comparing two intervals at the common endpoint after clearing powers of two.

For the counting argument, `depth_offset` separately proves a uniform bound with $S e^B(1+n)^2/(3\varepsilon)+1/3$ in place of the preceding factor. This is the bound used for $D_*$ in Proposition 7.2. The integer identity `depth_identity` is used for nonnegative shortening.

[`depth_identity`](lean/Records/Depth.lean#L18) · [`depth_weight`](lean/Records/Depth.lean#L35) · [`depth_offset`](lean/Records/ComparisonCost.lean#L85) · [`num_injective`](lean/Records/Numerator.lean#L91) · [`comparison_ratio`](lean/Records/ShortShift.lean#L45) · [`input_total`](lean/Records/FirstDisplacement.lean#L19) · [`barrier_cost_count`](lean/Records/FirstDisplacement.lean#L27) · [`signed_depth_identity`](lean/Records/FirstDisplacement.lean#L46) · [`signed_depth_unique`](lean/Records/FirstDisplacement.lean#L58) · [`depth_offset_fine`](lean/Records/FirstDisplacement.lean#L68) · [`first_displacement`](lean/Records/FirstDisplacement.lean#L113)

<a id="r7-2"></a>

### Proposition 7.2 · Large shortening

[`prop:long`](paper/main.tex#L1521) · [Audit](lean/Audit/Main.lean#L648)

The image word is measured on independent bits. The inserted string of zeros is used solely to place the numerator. The two pieces of the test list are treated separately. For shortening beyond the linear threshold the likelihood ratio absorbs the reciprocal of the whole cell volume.

[`long_image`](lean/Records/Large.lean#L58) · [`depth_transport`](lean/Records/Depth.lean#L45) · [`same_depth`](lean/Records/Depth.lean#L79) · [`Windows.split_gap`](lean/Records/CutGap.lean#L127) · [`DepthLaw.part`](lean/Records/LongPrice.lean#L29) · [`DepthLaw.one`](lean/Records/LongPrice.lean#L45) · [`DepthLaw.price`](lean/Records/LongPrice.lean#L82) · [`shortening_linear`](lean/Records/Charges.lean#L62)

<a id="r7-3"></a>

### Corollary 7.3 · An early cut

[`cor:short`](paper/main.tex#L1594) · [Audit](lean/Audit/Main.lean#L666)

`early_cut` returns $\ell<J$ and $S_\ell\log 2\le\ell\log 3+B$ at an actual odd cut. It bounds $r_0\log 2$ below by $W_\ell+\log\varepsilon-2\log(1+\ell)$ and above by $L_0\log 2$. The paper's $O(\log n)$ follows from $W_\ell\ge-B$ and the logarithmic scales. The drift proof uses `short_data`, which also leaves room for all the trials and bounds the cleared displacement.

[`cut_barrier`](lean/Records/ShortShift.lean#L54) · [`prefix_rate`](lean/Records/ShortShift.lean#L40) · [`short_data`](lean/Records/ShortShift.lean#L64) · [`Scale.Good.short`](lean/Records/ClockChoice.lean#L81) · [`early_cut`](lean/Records/FirstDisplacement.lean#L158)

## 8 · Aligning the two paths

<a id="r8-1"></a>

### Lemma 8.1 · A polynomial list of initial states

[`lem:initial`](paper/main.tex#L1629) · [Audit](lean/Audit/Main.lean#L678)

The candidate list records only bounded integers, including the signed initial displacement. A single list suffices for every continuation. The path-to-state argument is separate from the union bound over this list.

[`short_data`](lean/Records/ShortShift.lean#L64) · [`initialDifference`](lean/Records/Alignment.lean#L23) · [`alignedDifference`](lean/Records/Alignment.lean#L26) · [`alignment`](lean/Records/Alignment.lean#L29) · [`smallTerm`](lean/Records/Alignment.lean#L43) · [`alignment_bound`](lean/Records/Alignment.lean#L57) · [`mismatch`](lean/Records/Alignment.lean#L83) · [`Candidate`](lean/Records/Candidates.lean#L37) · [`startState`](lean/Records/Candidates.lean#L39) · [`candidates`](lean/Records/Candidates.lean#L44) · [`candidates_card`](lean/Records/Candidates.lean#L48) · [`candidate_mem`](lean/Records/Candidates.lean#L56) · [`competing_cover`](lean/Records/Candidates.lean#L83)

<a id="r8-2"></a>

### Lemma 8.2 · Cancellation

[`lem:absorb`](paper/main.tex#L1700) · [Audit](lean/Audit/Main.lean#L706)

The equality of states is tested at an actual odd time. Uniqueness of the number of odd returns identifies the common suffix. Cancellation is applied after reconnecting the portion removed in the earlier comparison. The resulting veto is at a protected test, including the shorter tie at margin zero. The short bound through bit m suffices for the drift proof. The version using the sum of m actual gaps excludes meetings throughout the larger interval stated in the article.

[`unique_odd_time`](lean/Records/Cancel.lean#L17) · [`Path.same_input`](lean/Records/Cancel.lean#L28) · [`cancel_at`](lean/Records/Cancel.lean#L36) · [`protected_cancel`](lean/Records/Cancel.lean#L60) · [`protected_time`](lean/Records/ProtectedTime.lean#L20) · [`no_balanced_run`](lean/Records/Diagonal.lean#L53)

<a id="r8-3"></a>

### Lemma 8.3 · Drift before the first test

[`lem:drift`](paper/main.tex#L1732) · [Audit](lean/Audit/Main.lean#L720)

The rival is evolved causally for every candidate, without first conditioning on a witness. When the running counts differ ($v\ne0$), a run of agreements restricts the possible bit strings through a divisibility condition. Equal counts require a separate argument using the common gain and cancellation at a protected odd time. With many predictable mismatches a product moment bounds their signed sum. The prefix event has an explicit finite price. `strong_drift` proves the cube-root version independently. `selection_V` uses the logarithmic choice for the full comparison.

[`State.step_holds`](lean/Records/State.lean#L63) · [`State.run_actual`](lean/Records/State.lean#L82) · [`State.run_drift`](lean/Records/State.lean#L108) · [`State.drift_tail`](lean/Records/State.lean#L120) · [`State.allowed_card`](lean/Records/Run.lean#L77) · [`State.run_cost`](lean/Records/Run.lean#L102) · [`Predictable.xi_lt_one`](lean/Records/Drift.lean#L38) · [`Predictable.moment_mean`](lean/Records/Drift.lean#L68) · [`Predictable.tail`](lean/Records/Drift.lean#L83) · [`quiet_interval`](lean/Records/QuietRun.lean#L67) · [`few_hits`](lean/Records/QuietRun.lean#L82) · [`no_balanced_run`](lean/Records/Diagonal.lean#L53) · [`warning_bound`](lean/Records/RunLaw.lean#L93) · [`short_warning`](lean/Records/Few.lean#L40) · [`prefix_drift`](lean/Records/PrefixDrift.lean#L33) · [`Scale.cube_price`](lean/Records/CubePrice.lean#L85) · [`strong_drift`](lean/Records/Strong.lean#L22)

<a id="r8-4"></a>

### Lemma 8.4 · Successive removal of terminal segments

[`lem:peel`](paper/main.tex#L1850) · [Audit](lean/Audit/Main.lean#L756)

After clipping, each removal leaves the earlier tests on the prefix. The last free block is matched conditional on its count. The probability bound is uniform in the exterior, and the constants are iterated with the list of cuts. The joint theorem permits every endpoint convention and reduces a signed integer at each modulus.

[`Fits`](lean/Records/Peel.lean#L32) · [`split_last`](lean/Records/Peel.lean#L55) · [`earlier`](lean/Records/Peel.lean#L98) · [`last_slice`](lean/Records/Peel.lean#L105) · [`peel_identity`](lean/Records/Peel.lean#L74) · [`peel`](lean/Records/Peel.lean#L132) · [`Windows.from_gap`](lean/Records/CutGap.lean#L60) · [`Spaced.fit`](lean/Records/Precision.lean#L66) · [`signed_tests`](lean/Records/SignedPeel.lean#L23) · [`signed_peel`](lean/Records/SignedPeel.lean#L48)

<a id="r8-5"></a>

### Lemma 8.5 · An exterior depending on the count

[`lem:flexible`](paper/main.tex#L1919) · [Audit](lean/Audit/Main.lean#L778)

Both the additive shift and the power of three may depend on the total number of ones. On fixing the prefix, their dependence on the last block is through its count. This justifies the last-block estimate before averaging the earlier tests.

[`flexible`](lean/Records/Local.lean#L20) · [`flexible_peel`](lean/Records/Local.lean#L23) · [`signed_flexible`](lean/Records/SignedPeel.lean#L28) · [`signed_peel`](lean/Records/SignedPeel.lean#L48)

<a id="r8-6"></a>

### Proposition 8.6 · A replacement of equal duration

[`prop:second`](paper/main.tex#L1964) · [Audit](lean/Audit/Main.lean#L788)

The formal proof permits an arbitrary signed displacement determined by the past and then specializes to the one forced by a meeting. For the upper bound, `tests_cell` encloses each admissible test in its closed arc of the same width. `signed_exterior` gives one natural representative modulo all the test moduli. The equal-time proof applies `peel` to this representative with fixed transformed count. The general `signed_peel` also allows the two exterior parameters to depend on the count. For a fixed past and candidate, numerator injectivity gives at most one original string per image. The image is enlarged to all replacement strings with the transformed tests and count. The product measure is used on this enlarged set. The likelihood ratio multiplies the resulting volume bound, without any independence assumption on a selected competitor.

[`State.offset_eq`](lean/Records/State.lean#L135) · [`signed_exterior`](lean/Records/Replace.lean#L63) · [`replaceable`](lean/Records/Replace.lean#L78) · [`replace_image`](lean/Records/Replace.lean#L82) · [`equal_time`](lean/Records/Replace.lean#L101) · [`past_bound`](lean/Records/Replace.lean#L128) · [`replacement_law`](lean/Records/Replace.lean#L146) · [`meeting_image`](lean/Records/Competition.lean#L29) · [`shiftCover`](lean/Records/Competition.lean#L82) · [`shiftCover_of_meeting`](lean/Records/Competition.lean#L87) · [`displacement_bound`](lean/Records/Competition.lean#L98) · [`displacement_linear`](lean/Records/Precision.lean#L94) · [`competition_linear`](lean/Records/Precision.lean#L114) · [`competition_law`](lean/Records/Competition.lean#L148) · [`Cut.hit`](lean/Records/Block.lean#L28) · [`cell`](lean/Records/Peel.lean#L18) · [`tests_cell`](lean/Records/Orbit.lean#L52) · [`full`](lean/Records/Competition.lean#L20) · [`peel`](lean/Records/Peel.lean#L132) · [`signed_peel`](lean/Records/SignedPeel.lean#L48)

<a id="r8-7"></a>

### Corollary 8.7 · A local estimate with observations

[`cor:local`](paper/main.tex#L2105) · [Audit](lean/Audit/Main.lean#L830)

The observed estimate restricts the invariant comparison to an event constant on the orbits. The bit mass is converted to a count at fixed duration by an exact entropy identity. The first and last strings are fixed by the allowed moves. The total variation assertion then follows from the summed absolute errors.

[`Layout.observes`](lean/Records/ObservedEvents.lean#L18) · [`observed_comparison`](lean/Records/ObservedEvents.lean#L33) · [`selection_V`](lean/Records/SelectionV.lean#L32) · [`fixed_mass`](lean/Records/CountV.lean#L28) · [`entropy_identity`](lean/Records/CountV.lean#L38) · [`count_transfer`](lean/Records/CountV.lean#L53) · [`count_Aplus`](lean/Records/CountV.lean#L70) · [`Band.observed_Aplus`](lean/Records/ProtectedLaw.lean#L20) · [`Band.reads_both`](lean/Records/ProtectedLaw.lean#L52) · [`Band.Matched.variation`](lean/Records/ReserveTV.lean#L69)

<a id="r8-8"></a>

### Lemma 8.8 · An event on a short interval of bits

[`lem:local-event`](paper/main.tex#L2163) · [Audit](lean/Audit/Main.lean#L852)

A designated interval of bits can be frozen. The proof clips the early cuts and extends the fixed interval on the right, leaving a long initial region available for the early tests. A separate identity shows that this extension preserves the probability of the event. The resulting estimate permits intervals up to one quarter of the spacing, twice the length needed here. No record condition is imposed.

[`fixed_middle`](lean/Records/Local.lean#L65) · [`local_event`](lean/Records/Local.lean#L108) · [`local_linear`](lean/Records/Local.lean#L132) · [`Windows.split_gap`](lean/Records/CutGap.lean#L127) · [`Tails.reads`](lean/Records/LocalInterval.lean#L22) · [`Tails.factor_middle`](lean/Records/LocalInterval.lean#L27) · [`Tails.interval_bound`](lean/Records/LocalInterval.lean#L49) · [`Tails.interval_law`](lean/Records/LocalInterval.lean#L68) · [`Tails.place_law`](lean/Records/Plunge.lean#L39)

<a id="r8-9"></a>

### Proposition 8.9 · The intercept tail in a cell

[`prop:tail`](paper/main.tex#L2200) · [Audit](lean/Audit/Main.lean#L872)

At moderate heights `Tails.inflated` allows the record witness and the high-intercept witness to be different members of one orbit. As in Lemma 6.3, Lean uses the auxiliary initial value $1/8$. The identity $h(S;1/8)=h(S;0)+G/8$ and the time-zero term of the occupation potential absorb the extra contribution. `Tails.moderate_range` applies `grouped_linear` directly to the enlarged invariant event. Its error and the irregular block mass can be absorbed up to a fixed power of the depth. For larger heights, one short interval has a large drop. The local estimate factors out the full cell volume and the height decay absorbs the remaining polynomial costs. The final statement is in counts.

[`Tails.covered`](lean/Records/Moderate.lean#L25) · [`Tails.moderate_add`](lean/Records/Moderate.lean#L35) · [`Tails.moderate_range`](lean/Records/Moderate.lean#L58) · [`Tails.height_bound`](lean/Records/Plunge.lean#L72) · [`Tails.fixed_plunge`](lean/Records/Plunge.lean#L54) · [`Tails.plunge_cost`](lean/Records/Plunge.lean#L82) · [`Tails.absorb_plunge`](lean/Records/PlungeScale.lean#L83) · [`Tails.large_range`](lean/Records/FarTail.lean#L24) · [`Tails.tail_probability`](lean/Records/TailBound.lean#L38) · [`Tails.intercept_tail`](lean/Records/TailBound.lean#L75) · [`Layout.missed`](lean/Records/Orbit.lean#L23) · [`Tails.inflated`](lean/Records/HighOrbit.lean#L162) · [`Tails.flow_shift`](lean/Records/HighOrbit.lean#L37) · [`Tails.large_potential`](lean/Records/HighOrbit.lean#L43) · [`Tails.inflated_bound`](lean/Records/HighOrbit.lean#L165) · [`grouped_linear`](lean/Records/Uniform.lean#L108)

## 9 · Starting integers and the remaining lifetime

<a id="r9-1"></a>

### Corollary 9.1 · Conditioning on future strings

[`cor:fair`](paper/main.tex#L2373) · [Audit](lean/Audit/Main.lean#L906)

The proof of Theorem 1.1 in this section uses an exact final-residue test and a separate enlargement bound for very short pieces. The uniform law on the union of actual starts is compared to fair strings by summation. Events may be arbitrary, including a single word. The tail estimate holds after conditioning. A separate argument covers requests varying with the duration when the weights agree.

[`Starts.last_iff`](lean/Records/LastCut.lean#L78) · [`Starts.digits_test`](lean/Records/Digits.lean#L93) · [`Starts.count_bucket`](lean/Records/Buckets.lean#L43) · [`Starts.Slice.count`](lean/Records/SliceBounds.lean#L61) · [`Starts.Slice.tail`](lean/Records/SliceBounds.lean#L90) · [`Starts.Slice.summed`](lean/Records/IntervalSum.lean#L26) · [`Starts.Slice.summed_tail`](lean/Records/IntervalSum.lean#L45) · [`Starts.Transfer.sum`](lean/Records/Aggregate.lean#L69) · [`Starts.mem_pool`](lean/Records/Samples.lean#L54) · [`Starts.Ready.flat`](lean/Records/IntegerLaw.lean#L58) · [`Starts.Law.compare_set`](lean/Records/AllPatterns.lean#L56) · [`Starts.Law.pattern_tail`](lean/Records/AllPatterns.lean#L69) · [`Starts.Law.condition`](lean/Records/AllPatterns.lean#L93) · [`Starts.Law.card_lower`](lean/Records/AllPatterns.lean#L101) · [`Starts.Law.events`](lean/Records/Fair.lean#L32) · [`Starts.laws`](lean/Records/SliceLaws.lean#L44) · [`Starts.transfer`](lean/Records/IntervalSum.lean#L77) · [`Starts.prepare`](lean/Records/IntegerLaw.lean#L30)

<a id="r9-2"></a>

### Lemma 9.2 · Survival under fair bits

[`lem:killed`](paper/main.tex#L2409) · [Audit](lean/Audit/Main.lean#L944)

The fixed-length fair-bit estimate controls both the square-root drift and the chance of death from bounded height. The reserve is iterated over complete blocks. The initial odd bit is outside the random string. Monotonicity permits a fixed starting height for the comparison even when the actual height is correlated with the string.

[`Starts.root_step`](lean/Records/FairDrift.lean#L23) · [`Starts.average_bdd`](lean/Records/FairDrift.lean#L47) · [`Starts.weak_fair`](lean/Records/FairDrift.lean#L52) · [`Starts.reserve`](lean/Records/FairDrift.lean#L70) · [`Starts.contraction_lt`](lean/Records/FairDrift.lean#L75) · [`Starts.killed`](lean/Records/FairDrift.lean#L77) · [`Starts.fair_survival`](lean/Records/FairSurvival.lean#L39) · [`Starts.first_odd`](lean/Records/FairSurvival.lean#L67) · [`Starts.continue_live`](lean/Records/FairSurvival.lean#L71) · [`Starts.live_forced`](lean/Records/FairSurvival.lean#L79) · [`Starts.free_decay`](lean/Records/Lifespan.lean#L59)

## 10 · Energy of the least representatives

<a id="r10-1"></a>

### Theorem 10.1 · Truncated energy and loss

[`thm:energy`](paper/main.tex#L2513) · [Audit](lean/Audit/Main.lean#L968)

Two finite decompositions over distinct levels replace integration and summation by parts, first for the margins and then for the logarithmic weights. The coefficient uses the least realization of every record. The shell estimate uses actual intervals depending on duration. A prescribed string of zeros forces loss at the next return. The delayed estimate bounds the original weight still carried by later records. Lowering the positive threshold only increases the immediate loss. The last group of results gives an executable rational computation when the finite set of durations is supplied.

[`EnergyStatement`](lean/Records/Synthesis.lean#L46) · [`Energy.margin_prefix`](lean/Records/Margin.lean#L57) · [`Energy.term_prefix`](lean/Records/Margin.lean#L66) · [`Energy.least_count`](lean/Records/Least.lean#L83) · [`Energy.coefficient_bounds`](lean/Records/Coefficient.lean#L54) · [`Energy.coefficient_size`](lean/Records/Coefficient.lean#L64) · [`Energy.layers`](lean/Records/Layers.lean#L20) · [`Energy.prefix_mass`](lean/Records/PrefixMass.lean#L63) · [`Energy.Strip.weighted`](lean/Records/Weighted.lean#L71) · [`Energy.strip_error`](lean/Records/Weighted.lean#L95) · [`Energy.shell_law`](lean/Records/Capacity.lean#L86) · [`Energy.stock_estimate`](lean/Records/ShellSum.lean#L65) · [`Energy.trigger_exists`](lean/Records/Eviction.lean#L28) · [`Energy.Trigger.many`](lean/Records/Eviction.lean#L77) · [`Energy.loss_estimate`](lean/Records/Immediate.lean#L59) · [`Energy.delay_estimate`](lean/Records/Delayed.lean#L65) · [`Energy.Results`](lean/Records/EnergyLaw.lean#L32) · [`Energy.energy_law`](lean/Records/EnergyLaw.lean#L45) · [`Energy.Results.lower_margin`](lean/Records/Synthesis.lean#L51) · [`Energy.energy`](lean/Records/ShellSum.lean#L84) · [`Gaps.listMargin`](lean/Records/ListCounts.lean#L96) · [`Gaps.list_margin_eq`](lean/Records/ListCounts.lean#L99) · [`Gaps.list_total`](lean/Records/ListCounts.lean#L109) · [`Exact.maximum_cast`](lean/Records/Rational.lean#L25) · [`Exact.accepts_iff`](lean/Records/Rational.lean#L64) · [`Exact.value_cast`](lean/Records/Rational.lean#L81) · [`Exact.row_cast`](lean/Records/Rational.lean#L92) · [`Exact.evaluate_cast`](lean/Records/Rational.lean#L101)

<a id="r10-2"></a>

### Proposition 10.2 · The full period

[`prop:period`](paper/main.tex#L2612) · [Audit](lean/Audit/Main.lean#L1026)

The positive rows of the endpoint table are put in bijection with the least starts. The exact identity and the fixed row at one are unconditional. The two asymptotic inequalities use the truncated loss. The loss is summed over representatives already present at depth $n$. Comparing consecutive totals also requires an upper bound for the contribution of representatives entering at depth $n+1$.

[`Energy.board`](lean/Records/TableRows.lean#L26) · [`Energy.active_sum`](lean/Records/TableRows.lean#L37) · [`Energy.attained`](lean/Records/TableRows.lean#L57) · [`Energy.inject`](lean/Records/TableRows.lean#L69) · [`Energy.price_entry`](lean/Records/TableRows.lean#L79) · [`Energy.least_iff`](lean/Records/OldStarts.lean#L25) · [`Energy.whole_period`](lean/Records/OldStarts.lean#L72) · [`Energy.table_at_one`](lean/Records/FixedRow.lean#L40) · [`Energy.fixed_value`](lean/Records/FixedRow.lean#L65) · [`Energy.omit_fixed`](lean/Records/FixedRow.lean#L75) · [`Energy.board_lower`](lean/Records/FixedRow.lean#L82) · [`Energy.oldLoss`](lean/Records/OldStarts.lean#L87) · [`Energy.partial_loss`](lean/Records/OldStarts.lean#L89) · [`Energy.scale_lower`](lean/Records/WholeTable.lean#L32) · [`Energy.table_gain`](lean/Records/WholeTable.lean#L44)
