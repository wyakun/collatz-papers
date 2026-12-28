# Collatz papers

Six papers by Yakun Wang on the Collatz map. Each directory contains a paper in PDF and TeX, a Lean project, a verification index and instructions for reproducing the checks. The Hexagon links point to the first version of each paper.

Keep the six directories together when building the Lean projects. Some projects import source files from the earlier papers. The individual verification indexes specify which results use external mathematical inputs.

## Critical Weights and the 2-Adic Dimension of Collatz Records

**Yakun Wang** · 28 December 2026

[Hexagon v1](https://hexagonmath.org/2612.10504v1) · [Paper (PDF)](record-laws/paper/main.pdf) · [TeX source](record-laws/paper/main.tex) · [Article and build instructions](record-laws/README.md) · [Lean proofs](record-laws/lean/Weights.lean) · [Verification index](record-laws/verification.md) · [Integer verification](record-laws/checks/README.md) · [Verification results](record-laws/results/README.md)

An odd integer can win an intercept comparison at one depth and lose it at the next. We count the integers that have ever appeared as least starting labels. We also determine the Hausdorff dimension of the $2$-adic starts that win at every depth.

**Keywords** · Collatz map, inverse histories, intercept records, critical exponents, Hausdorff measure, $2$-adic integers.

For $\theta=H_2(\log_3 2)$, the [number of labels](record-laws/verification.md#r1-1) up to $Y$ has order $Y^\theta(\log Y)^{-3/2}$. The [infinite record set](record-laws/verification.md#r1-2) has dimension $\theta$ and zero $\theta$-dimensional measure. The [weighted estimates](record-laws/verification.md#r1-3) cover all durations. Combined with the old-label loss in [Digit Laws](critical-records/) they give [eventual strict decrease](record-laws/verification.md#r7-3) of the total score.

The [Lean proofs](record-laws/verification.md#scope) cover all 33 numbered results. Where needed, they assume the existence of a finite table satisfying two families of integer inequalities. A witness is checked outside Lean by exact integer arithmetic. Only [Corollary 7.3](record-laws/verification.md#r7-3) also uses two external Diophantine theorems. The survival transition, a dimension bound below $29/30$, the [spectrum of all nonnegative gain rates](record-laws/verification.md#r9-3) and the [zero-dimensional lowest level](record-laws/verification.md#r1-5) containing $15/431$ need none of these inputs.

### Use of artificial intelligence

Yakun Wang initiated and directed this project and provided feedback throughout. Inspired by the constructions of the hyperreal and surreal numbers, he proposed retaining information about the arithmetic history of an integer under Collatz iteration. He also proposed studying energy through collections of trajectories and constructing competing histories by redistributing divisions by two while preserving the endpoint. The present paper grew out of the study of which starting integers appear in these comparisons and which histories continue to win at every depth.

The mathematical framework of this paper and several of its main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models substantially developed the initial ideas and carried out much of the subsequent work, including constructing, drafting, and reviewing the mathematical proofs, formalizing the results in Lean, preparing and checking the finite computations, and revising the manuscript.

Lean proofs have been completed for all numbered mathematical results in this paper, with the finite arithmetic certificate and the two external Diophantine theorems specified above taken as explicit inputs where needed. The author has not independently checked every step of the informal proofs.

## Algebraic Independence at the Last Crossings of Collatz Trajectories

**Yakun Wang** · 28 December 2026

[Hexagon v1](https://hexagonmath.org/2612.10223v1) · [Paper (PDF)](last-crossings/paper/main.pdf) · [TeX source](last-crossings/paper/main.tex) · [Article and build instructions](last-crossings/README.md) · [Lean proofs](last-crossings/lean/Crossings.lean) · [Verification index](last-crossings/verification.md)

Observe a finite trajectory at the last input at or below each intermediate height. How often can a tuple of these states satisfy a sparse polynomial equation, even with common complex parameters and small errors in the observation dates?

The constructions of the hyperreal and surreal numbers suggested asking which features of a trajectory's arithmetic history survive rescaling. We take real limits of normalized heights while keeping the states and inverse prefix coefficients in an ultrapower of the rationals.

[Theorem 1.1](last-crossings/verification.md#r1-1) gives two finite counts. [Theorem 4.1](last-crossings/verification.md#r4-1) describes the exceptional intervals by affine maps of parity words. On surviving levels it gives separate algebraic independence results for states and inverse prefix pairs, almost everywhere for every product of finite atomless Borel measures. [Corollary 5.4](last-crossings/verification.md#r5-4) compares shortcut, odd and ordinary sampling.

[Theorem 6.1](last-crossings/verification.md#r6-1) recovers the surviving width in bits per step. First take the window ultralimit of the count divided by $N^k$, then send the tolerance to zero. With powers of 2 and 3 allowed, four terms suffice for the $k$-th roots to converge to the width as $k$ grows, even without parameters. [Theorem 6.6](last-crossings/verification.md#r6-6) shows that three terms fail in general for every fixed degree bound. At fixed positive tolerance three terms already force zero counts for sufficiently large $k$. [Theorem 6.4](last-crossings/verification.md#r6-4) realizes every relatively closed survivor set with the same linear profile and a minimum of $N+O(1)$ bits.

The [Lean development](last-crossings/lean/) covers [all 20 numbered results](last-crossings/verification.md#numbered-results). The rational Subspace Theorem and characteristic-zero Newton–Puiseux are [explicit external inputs](last-crossings/README.md#external-inputs) where needed. The prescribed-set theorem and its block test use neither. See the [build and audit instructions](last-crossings/README.md#building-and-checking).

### Use of artificial intelligence

Yakun Wang initiated and directed this project and provided feedback throughout. Inspired by the constructions of the hyperreal and surreal numbers, he proposed recording the arithmetic history of a Collatz trajectory beyond its current state and step count. He asked which features of that history could be retained in a scaling limit.

The mathematical framework of this paper and several of its main results emerged from discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The framework combines real limits of normalized heights with the study of algebraic independence over fields that depend on the scale. The models substantially developed the initial ideas and carried out much of the subsequent work, including constructing, drafting, and reviewing the mathematical proofs, formalizing the results in Lean, preparing the finite checks, and revising the manuscript.

Lean proofs have been completed for all numbered mathematical results in this paper, with the two external theorems specified above taken as explicit inputs where needed. The author has not independently checked every step of the informal proofs.

## Optimal Inverse Histories and Component Energies for the Collatz Map

**Yakun Wang** · 27 December 2026

[Hexagon v1](https://hexagonmath.org/2612.09500v1) · [Paper (PDF)](optimal-histories/paper/main.pdf) · [TeX source](optimal-histories/paper/main.tex) · [Article and build instructions](optimal-histories/README.md) · [Lean proofs](optimal-histories/lean/Histories.lean) · [Verification index](optimal-histories/verification.md)

Motivated by the constructions of the hyperreal and surreal numbers, we ask what finite observations can reveal about arbitrarily long Collatz histories. The different ways of reaching an integer give rise to well-ordered sets whose least elements determine the energy of each orbit component.

**Keywords** · Collatz map, Syracuse map, inverse histories, orbit components, well-ordered sets, Cantor–Bendixson derivatives, total variation.

[Theorem 1.1](optimal-histories/verification.md#r1-1) gives convergence in $\ell^1$ of the observed groups to the component energies. [Theorem 1.2](optimal-histories/verification.md#r1-2) identifies the permanent winners and their exact masses. [Proposition 4.4](optimal-histories/verification.md#r4-4) shows that admitting shorter histories preserves all positive-order Cantor–Bendixson derivatives through $\omega$. A component has finitely many permanent winners if and only if it contains a cycle. [Theorem 6.2](optimal-histories/verification.md#r6-2) gives a finite procedure to list them for a given cycle. [Proposition 5.3](optimal-histories/verification.md#r5-3) characterizes attainment of the supremum in an escaping component.

[Theorem 1.3](optimal-histories/verification.md#r1-3) gives two separate criteria equivalent to the Collatz conjecture. The paper leaves the conjecture open. [Theorem 8.1](optimal-histories/verification.md#r8-1) gives a polynomial calculation for a single endpoint.

The [Lean project](optimal-histories/lean/) covers [29 numbered results](optimal-histories/verification.md#scope) without external mathematical inputs. It uses elementary modules from [Joint Residue Laws](fourier-rees/) and [Digit Laws](critical-records/). See the [build instructions and independent checks](optimal-histories/README.md#building-and-checking).

### Use of artificial intelligence

Yakun Wang initiated and directed this project and provided feedback throughout. Drawing inspiration from the constructions of the hyperreal and surreal numbers, the author proposed retaining information about the history of an integer under Collatz iteration. He also proposed exploring the definition of energy in terms of collections of trajectories and the construction of competing histories by redistributing divisions by two while preserving the endpoint.

The framework of optimal inverse histories and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models substantially developed these ideas, worked out and drafted the mathematical proofs, formalized the results in Lean, and prepared and revised the manuscript. All numbered mathematical results have been formally verified in Lean. The author has not independently checked every step of the informal proofs.

## Digit Laws for Record Inverse Histories of the Collatz Map

**Yakun Wang** · 26 December 2026

[Hexagon v1](https://hexagonmath.org/2612.08529v1) · [Paper (PDF)](critical-records/paper/main.pdf) · [TeX source](critical-records/paper/main.tex) · [Article and build instructions](critical-records/README.md) · [Lean proofs](critical-records/lean/Records.lean) · [Verification index](critical-records/verification.md)

Fix an odd endpoint and compare the affine intercepts of all its inverse histories of at most $n$ odd steps. Suppose the observed history attains the maximum at depth $n$ and strictly improves the maximum at depth $n-1$. How much does this tell us about the parities **after** the endpoint?

[Theorem 1.1](critical-records/verification.md#r1-1) counts actual starts in translated intervals, including intervals exponentially shorter than $3^n$. Within a common precision budget one can prescribe ternary and internal binary digits of the start and still obtain the fair probability of every future string with a vanishing relative error. [Theorems 1.2–1.4](critical-records/verification.md#r1-2) give the record mass in a fixed band, stability of the boundary bits, and estimates for remaining lifetime and descent. [Section 10](critical-records/verification.md#r10-1) concerns logarithmic increments over the least representatives.

The [Lean development](critical-records/lean/) uses the two earlier source trees below. Its [verification index](critical-records/verification.md#scope) covers 44 numbered statements. The mass estimates are unconditional in Lean. The digit laws and their applications take [two external number-theoretic inputs](critical-records/README.md#external-inputs). See the [reproduction instructions](critical-records/README.md#building-and-checking).

### Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas and provided feedback throughout. The core approach and several of the main results emerged through discussions between the author and OpenAI's GPT models. The models substantially extended the initial arguments, developed and drafted the mathematical proofs, formalized the results in Lean, and prepared and revised the manuscript. The Lean verification of the main results uses the two external Diophantine theorems specified above. The author has not independently checked every step of the informal proofs.

## Joint Residue Laws for Collatz Words and Two Conjectures of Rees

**Yakun Wang** · 24 December 2026

[Hexagon v1](https://hexagonmath.org/2612.07147v1) · [Paper (PDF)](fourier-rees/paper/main.pdf) · [TeX source](fourier-rees/paper/main.tex) · [Article and build instructions](fourier-rees/README.md) · [Lean proofs](fourier-rees/lean/Collatz.lean) · [Verification index](fourier-rees/verification.md)

Prescribe a list of division exponents of the odd Collatz map and take its least positive odd realization. How much of the next parity word looks random once part of the start is known? The article gives a joint relative asymptotic for two residues and a real interval in either of two normalized coordinates. It applies to independent geometric gaps and to uniform positive compositions at every admissible total.

[Corollary 1.4](fourier-rees/verification.md#r1-4) gives the probability of each future parity word within the available precision. [Corollary 8.2](fourier-rees/verification.md#r8-2) proves [Rees’s Conjectures 1 and 4.1](https://arxiv.org/abs/2404.12279v2). The endpoint law gives the factor $4$ in place of $4s$. The digit estimate concerns the unreduced sum. The [block notes](fourier-rees/blocks.md) explain how to use the conditional estimates in a longer word.

The [independent Lean project](fourier-rees/lean/) covers 58 numbered statements. Its principal conclusions take [two external Diophantine theorems](fourier-rees/README.md#external-inputs) as explicit inputs. Their proofs are not included in the Lean project. The [product-law statement](fourier-rees/lean/Collatz/Precision/Geometric.lean) tests the actual odd iterate and the signed digit sum. See the [verification scope](fourier-rees/verification.md#scope) and [reproduction commands](fourier-rees/README.md#building-and-checking).

### Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas, and provided feedback throughout. The core mathematical approach and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models then substantially extended these initial ideas, developed and drafted the mathematical proofs, formalized the main results in Lean, and prepared and revised the manuscript. All main results have been formally verified in Lean, with two external Diophantine theorems as explicit inputs. The author has not independently checked every step of the informal proofs.

## First Descent from Shifted Powers under the Collatz Map

**Yakun Wang** · 23 December 2026

[Hexagon v1](https://hexagonmath.org/2612.06536v1) · [Paper (PDF)](shifted-powers/paper/main.pdf) · [TeX source](shifted-powers/paper/main.tex) · [Article and build instructions](shifted-powers/README.md) · [Lean proofs](shifted-powers/lean/Collatz.lean) · [Verification index](shifted-powers/verification.md)

If a Collatz orbit ends above its start, how likely is it to have stayed above the start throughout? The paper compares these two events on the same dyadic block, derives their joint laws by parameter valuation and excess odd count, and gives a local criterion for polynomial starting values.

For the shift by two in odd degree, the survival probability at every positive time is exactly the fair-word probability. See [Corollary 7.7](shifted-powers/verification.md#r7-7) and its [Lean proof](shifted-powers/lean/Collatz/Boundary/OddShift.lean).

The [article directory](shifted-powers/) contains the manuscript, the dependency lock, the Lean audits for all 66 numbered statements and the [finite checks](shifted-powers/checks/). The [scope notes](shifted-powers/verification.md#scope) explain the hypotheses of the polynomial results and the limits of the formal verification.

### Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas, and provided feedback throughout. The core mathematical approach and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models then substantially extended these initial ideas, developed and drafted the mathematical proofs, formalized the main results in Lean, and prepared and revised the manuscript. All main results have been formally verified in Lean; the author has not independently checked every step of the informal proofs.
