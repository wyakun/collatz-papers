# Using a free block inside a longer parity word

[Article](paper/main.pdf) · [Verification index](verification.md) · [External inputs](README.md#external-inputs) · [Finite block audits](lean/Audit/Blocks.lean)

The fixed-first-letter results are **[Proposition 6.8](verification.md#r6-8)** (one matching for linear initial exponents, B.P) and **[Corollary 6.9](verification.md#r6-9)** (conditional Fourier sums and translated intervals, B.C). For an unrestricted first letter cite **[Corollary 6.10](verification.md#r6-10)**. The additional finite lemmas below are in the Lean library. They explain how to use these results in a proof involving several internal blocks. The article makes no assertion about a family selected by record or survival conditions.

## Which parameters are fixed?

Let the free word have length $d$ and $s$ ones, with the first letter fixed to one. Positions are zero based. Assume $\epsilon d\le s\le(1-\epsilon)d$ for a fixed $0<\epsilon<1/2$. The law is uniform on the $\binom{d-1}{s-1}$ words. Letters outside the block and the counts of all blocks can be fixed before sampling when that conditioning leaves the stated uniform laws.

| Step | What may be chosen |
| --- | --- |
| 1 | Fix $\epsilon,B_1,A>0$. For B.P also fix $\gamma>0$. The analytic inputs are S23 and BLS. |
| 2 | For large $d$ and admissible $s$, choose the matching $\mathcal T$. Pair starts $j$ satisfy $1\le j$ and $j+1<d$. |
| 3 | Fix $0\le h,p\le B_1d$ and an observation $g$ unchanged by every prescribed swap. |
| 4 | On each nonempty fibre $t$, use its own interval, rotation, endpoint rule and permitted perturbation of the coordinate. |
| 5 | Average with the original fibre masses. A bounded signed weight can couple the observations of different independent blocks. |

The choice in step 2 works for all exponents in step 3. The expectation in step 5 is bounded for each fixed choice of the exponents. Moving a supremum over exponents inside it requires another argument. In particular $3^h2^p$ may exceed the number of words. The precision in these two results controls a Fourier band or an interval on a circle.

## One block

Put $N=2^d$, $M=3^s$, $H=3^h$ and $P=2^p$. Let $B$ be the affine numerator of the block, so that $NT^d x=Mx+B$ on its input class. Write $[z]_m$ for the least nonnegative residue. The coordinates in [Lemma 2.2](verification.md#r2-2) are

```math
 X=\frac{[-(MH)^{-1}B]_{NP}}{NP},\qquad
 Y=\frac{[(NP)^{-1}B]_{MH}}{MH},\qquad
 0<Y-X<2^{-s}/(HP).
```

**B.P.** In a mixed pair at $j,j+1$, let $i$ be one plus the number of ones strictly before $j$. Moving its one to the right changes $kY$ modulo one by $[k\,2^{-(d+p-j)}]_{3^{i+h}}/3^{i+h}$. Let $m_k$ count mixed pairs for which this change has distance greater than $10^{-5}$ from an integer. For some $u,C>0$ the matching satisfies

```math
 \sum_{1\le |k|\le 2^{ud}}\mathbb E\exp(-\gamma m_k)\le C d^{-A}.
```

Use [`Collatz.Exchange.LargeShifts.uniform`](lean/Collatz/Exchange/LargeShifts.lean#L148) with [`Collatz.Matching.positive`](lean/Collatz/Matching/Positive.lean#L19). The Lean frequency set [`Collatz.Fourier.band`](lean/Collatz/Fourier/Sample.lean#L25) excludes zero and has strict endpoints at $F=\lfloor 2^{ud}\rfloor+1$. At [Theorem 2.4](verification.md#r2-4) the range of shifts is tied to the article's small width. Proposition 6.8 separates the two scales.

**B.C.** Put $t=g(W)$, $\pi_t=\mathbb P(g(W)=t)$ and write $\mathbb E_t$ for the conditional expectation. An important observation records the unpaired letters and the count of ones in each pair. Its law on orientations gives [Lemma 2.5](verification.md#r2-5). One can also use any coarser invariant observation. Empty cells never enter the sum.

For suitable $u,v,C>0$, the order of the operations is

```math
 \sum_t\pi_t\sum_{0<|k|<F}
       \vert \mathbb E_t\exp(2\pi i kY)\vert\le C d^{-A}.
```

There are $e_t\ge0$ with $\sum_t\pi_t e_t\le C d^{-A}$. On every cell the absolute Fourier sum for any $x_t$ within $2^{-s}$ of $Y$ is at most $e_t$. Simultaneously, if $I\subset[0,1]$ has length $w\ge2^{-vd}$, then for every real $b$,

```math
 \vert \mathbb P_t(\lbrace x_t+b\rbrace\in I)-w\vert\le w e_t .
```

For fixed exponents and observation, the total mass of cells with $e_t>d^{-A/2}$ is at most $C d^{-A/2}$ by Markov’s inequality. This controls the mass discarded when a proof needs a uniform error on the remaining cells. If a subsequent argument conditions on a rare event, the cost of discarding these cells must be compared with the probability of that event.

Here braces denote fractional part. The interval may include either endpoint. In particular one can use the source coordinate $X$. An interval crossing the cut can be tested by first rotating the coordinate. Keep the original endpoint convention when a point lies on the cut.

| Operation | Lean declarations |
| --- | --- |
| Record unpaired letters and pair counts | [`Collatz.Matching.Fibres.observed`](lean/Collatz/Matching/Observed.lean#L28), [`Collatz.Matching.Fibres.observed_stable`](lean/Collatz/Matching/Observed.lean#L38), [`Collatz.Matching.Fibres.cosine_product`](lean/Collatz/Matching/Observed.lean#L164) |
| Use an invariant observation on the support | [`Collatz.Matching.Fibres.Stable`](lean/Collatz/Matching/Fibres.lean#L24), [`Collatz.Matching.Fibres.restrict_stable`](lean/Collatz/Matching/Weights.lean#L27), [`Collatz.Matching.Fibres.average`](lean/Collatz/Matching/Fibres.lean#L46) |
| Keep absolute values inside the fibre average | [`Collatz.Matching.Fibres.conditional_band`](lean/Collatz/Matching/Fibres.lean#L94), [`Collatz.Exchange.BlockLaw.conditional_windows`](lean/Collatz/Exchange/BlockLaw.lean#L106) |
| Vary the coordinate and the translated interval together | [`Collatz.Exchange.BlockLaw.conditional_coordinates`](lean/Collatz/Exchange/Coordinates.lean#L52), [`Collatz.Exchange.BlockLaw.left_near`](lean/Collatz/Exchange/BlockLaw.lean#L37), [`Collatz.Exchange.BlockLaw.Windows`](lean/Collatz/Exchange/BlockLaw.lean#L49) |
| Check closeness only on the current fibre | [`Collatz.Exchange.BlockLaw.Windows.on_support`](lean/Collatz/Exchange/FibreBounds.lean#L25) extends the coordinate by $Y$ elsewhere. |
| Bound the total probability of large errors | [`Collatz.Exchange.BlockLaw.exceptional_mass`](lean/Collatz/Exchange/FibreBounds.lean#L48) also accepts the padded law in 6.10. |
| Insert bounded complex Fourier weights or bounded real interval weights | [`Collatz.Matching.Fibres.weighted`](lean/Collatz/Matching/Weights.lean#L37), [`Collatz.Matching.Fibres.weighted_relative`](lean/Collatz/Matching/Weights.lean#L56) |

The smoothing input is [Lemma 2.6](verification.md#r2-6), specifically [`Collatz.Fourier.Sample.translated`](lean/Collatz/Fourier/Translated.lean#L41). For $1\le R$, $R^3\le F$, $|x-Y|\le1/R$ the error is at most $w\sigma_t+(6/R)(1+\sigma_t)$, where $\sigma_t$ is the absolute sum for $Y$. This estimate allows $\sigma_t>1$. The perturbation of the absolute sum itself costs at most $4\pi(F-1)^2 2^{-s}$ by [`Collatz.Fourier.Sample.move_error`](lean/Collatz/Fourier/Perturb.lean#L55).

## A free first letter

Use **[Corollary 6.10](verification.md#r6-10)** for a uniform choice among all $\binom{d}{s}$ words. This includes blocks with arbitrarily many leading zeroes. Apply the preceding estimates to the uniformly padded block obtained by inserting a one before position zero. The matching excludes that inserted bit. There is no exceptional set from an initial run of zeroes.

With a plus sign denoting the padded word, $B^+=3^s+2B$ and

```math
 3 X^+\equiv X+\frac{[-3^{-(s+h)}3^s]_{2^{d+1+p}}}{2^{d+1+p}}\pmod{1} .
```

The shift is constant. The coefficient at frequency $k$ for $X$ has the same modulus as that at $3k$ for $X^+$. Reduce the exponent of the frequency band so it fits after tripling. For the free block the permitted perturbation is $|x-X|\le2^{-s}$, which includes $Y$. The test uses the original $s,d$ throughout.

| Step | Lean declarations |
| --- | --- |
| Insert the fixed bit solely for sampling | [`Collatz.Exchange.FreeWord.padding`](lean/Collatz/Exchange/FreeWord.lean#L43), [`Collatz.Exchange.FreeWord.erase_turn`](lean/Collatz/Exchange/FreeWord.lean#L49), [`Collatz.Exchange.FreeWord.stable_removed`](lean/Collatz/Exchange/FreeStages.lean#L26) |
| Recover the schedule with its original endpoint | [`Collatz.Exchange.FreeWord.local_bits`](lean/Collatz/Exchange/FreeWord.lean#L75), [`Collatz.Exchange.FreeWord.local_end`](lean/Collatz/Exchange/FreeWord.lean#L93), [`Collatz.Exchange.FreeWord.numerator`](lean/Collatz/Exchange/FreeWord.lean#L98) |
| Pass to the subfamily of frequencies | [`Collatz.Exchange.FreeWord.triple`](lean/Collatz/Exchange/FreeWord.lean#L135), [`Collatz.Fourier.Sample.triple_error`](lean/Collatz/Fourier/Triple.lean#L33) |
| Apply the conditional estimate | [`Collatz.Exchange.FreeWord.conditional_free`](lean/Collatz/Exchange/FreeBlock.lean#L96), [`Collatz.Exchange.FreeWord.Controls`](lean/Collatz/Exchange/FreeBlock.lean#L27), [`Collatz.Exchange.FreeWord.target_near`](lean/Collatz/Exchange/FreeBlock.lean#L37) |

In Lean the original positions are stored as $1,\ldots,d$ and the inserted one as position zero. A draw therefore uses `Cell (s+1) (d+1) g`. The tested schedule `localWord d W` restores positions $0,\ldots,d-1$. When an observation is defined on the original positions, remove the inserted bit before applying it. A history passed to a later test consists of the sampled words, so decode any padded entry before reading its original bits.

## Internal coordinates

For this calculation let the block contain $r$ ones. Call its starting bit $u$, the numbers of ones before and after it $a,c$, and the total $n=a+r+c$. The cut is $b=u+d+p$ with $p\ge0$. For an additional global ternary exponent $h'$ put

```math
 \Theta(m,b,D)=\frac{[-3^{-m}D]_{2^b}}{2^b}.
```

The affine numerator of the entire word has the form

```math
 B_{\mathrm{all}}=D+2^u3^c B_{\mathrm{block}}.
```

The part $D$ is determined by the exterior and the counts. The following identity is exact, including at grid boundaries.

```math
 \Theta(n+h',b,B_{\mathrm{all}})
 =\lbrace X_{\mathrm{block}}(a+h',p)+\Theta(n+h',b,D)\rbrace,
 \qquad p=b-u-d .
```

Indeed, multiplication by $3^c$ cancels the $c$ later ones in the inverse power. Multiplication by $2^u$ cancels the first $u$ binary places in the denominator. Contributions at positions at least $b$ vanish modulo $2^b$. The total number of ones must stay fixed in this argument. The locations of later ones can vary while their number still enters the earlier coefficients.

- [`Collatz.Exchange.Interior.contribution`](lean/Collatz/Exchange/Interior.lean#L40) splits the actual numerator using a schedule of one positions. [`Collatz.Exchange.Interior.inside`](lean/Collatz/Exchange/Interior.lean#L121) translates the resulting circle coordinate.
- [`Collatz.Exchange.Interior.block`](lean/Collatz/Exchange/Interior.lean#L111) allows an arbitrary exterior $D$. [`Collatz.Exchange.Interior.invisible`](lean/Collatz/Exchange/Interior.lean#L69) removes multiples of $2^b$.
- [`Collatz.Exchange.Successive.control`](lean/Collatz/Exchange/Successive.lean#L61) gives the half-open interval estimate with an exterior depending on earlier words. [`Collatz.Exchange.Successive.stage`](lean/Collatz/Exchange/Successive.lean#L75) packages the estimate as a stage. [`Collatz.Exchange.Successive.stage_mean`](lean/Collatz/Exchange/Successive.lean#L90) identifies its mean error with the sum in B.C.
- With leading zeroes allowed, use [`Collatz.Exchange.FreeWord.control`](lean/Collatz/Exchange/FreeStages.lean#L37), [`Collatz.Exchange.FreeWord.stage`](lean/Collatz/Exchange/FreeStages.lean#L54) and [`Collatz.Exchange.FreeWord.stage_mean`](lean/Collatz/Exchange/FreeStages.lean#L67) with the same exterior. The inserted one contributes nothing to the tested numerator, $a$ or $c$.

## Several successive tests

Suppose that after fixing exterior information the remaining blocks are independent. Each test can read the earlier blocks and its own block. Its width $w_i$ is fixed. For every earlier history, assume the absolute error on the current cell $t_i$ is at most $w_i e_i(t_i)$. The error function depends only on that block's observation. All these assumptions are explicit in [`Collatz.Fourier.Ordered.Stage`](lean/Collatz/Fourier/Ordered.lean#L53). In particular the sampling law of a later stage is fixed even if its test changes with the history.

Let $E$ denote success at every stage, $w=\prod_i w_i$ and $\bar e_i=\mathbb E e_i$. For any real $f=f(t_1,\ldots,t_\ell)$ with $|f|\le1$,

```math
 \vert \mathbb E(f\mathbf{1}_E)-w\mathbb E f\vert
 \le w(\prod_{i=1}^{\ell}(1+\bar e_i)-1).
```

First condition on the complete tuple $t$. Integrate the last block and work backwards. The conditional absolute error is at most $w(\prod_i(1+e_i(t_i))-1)$. Multiply by the weight only after this step. Independence gives the product of the mean factors. The function $f$ can couple all the observations. For $0\le \bar e_i\le E_0\le1$ the right side is at most $w(2^\ell-1)E_0$.

| Step | Lean declarations |
| --- | --- |
| Replace the word and its observation by two draws | [`Collatz.Exchange.Successive.disintegrate`](lean/Collatz/Exchange/Successive.lean#L38) |
| Give the product law and success probability on a fixed tuple | [`Collatz.Fourier.Ordered.Trace`](lean/Collatz/Fourier/Ordered.lean#L65), [`Collatz.Fourier.Ordered.success`](lean/Collatz/Fourier/Ordered.lean#L70), [`Collatz.Fourier.Ordered.pointwise`](lean/Collatz/Fourier/Ordered.lean#L105) |
| Compare sampling by stage with conditioning on all observations | [`Collatz.Fourier.Ordered.run`](lean/Collatz/Fourier/Ordered.lean#L196), [`Collatz.Fourier.Ordered.avg`](lean/Collatz/Fourier/Ordered.lean#L88), [`Collatz.Fourier.Ordered.run_eq`](lean/Collatz/Fourier/Ordered.lean#L216) |
| Bound a weighted joint count, then use a common error bound | [`Collatz.Fourier.Ordered.weighted`](lean/Collatz/Fourier/Ordered.lean#L183), [`Collatz.Fourier.Ordered.successive`](lean/Collatz/Fourier/Ordered.lean#L232), [`Collatz.Fourier.Ordered.uniform`](lean/Collatz/Fourier/Ordered.lean#L262) |

For a bounded number of blocks with lengths in $[c_1 L,C_1 L]$, the mean error from B.C is $O(L^{-A})$ on each admissible group. Since $w_i\le1$, a lower bound $w\ge2^{-\eta L}$ with $\eta\le v c_1$ suffices for the width requirements. A separate exceptional set of mass $\tau$ can cost an additive $O(\tau)$ before normalization. Check its size against $w$.

## What an application to retained words must still prove

1. **Sampling.** Choose the fixed or free first-letter law and account for any stopping letter. Prove uniformity and independence after grouping and bound the total mass of atypical groups. Corollary 6.10 handles leading zeroes within a uniform block.
2. **Choice of blocks.** Keep all pairs inside the allowed free regions. Verify the linear size and count bounds and the order of the cuts. A later block must not affect an earlier test.
3. **Selection.** Prove that the weight is invariant under the chosen swaps, or compare it with one that is. The present estimate has no term that controls how often a record changes under a swap.
4. **Dividing by the selected mass.** If $f$ is an indicator of mass $\alpha>0$, the resulting relative error after conditioning can be as large as $(\prod_i(1+\bar e_i)-1)/\alpha$. A separate lower bound on $\alpha$ and control of all replacement errors are essential.

The correspondence with odd trajectories uses [Lemma 2.1](verification.md#r2-1) and [`Collatz.parity_bijective`](lean/Collatz/Basic/Parity.lean#L83), including words with leading zeroes. The unscreened integer counts appear in [Theorem 8.6](verification.md#r8-6) and [Corollary 8.7](verification.md#r8-7). They impose no record condition.

Run `python -B checks/blocks.py` for exact small examples of the padding identity, rotations, later-bit truncations and the ordered estimate with weights on several cells. The analytic estimates have no numerical width attached.
