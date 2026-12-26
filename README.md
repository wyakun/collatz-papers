# Collatz papers

## Digit Laws for Record Inverse Histories of the Collatz Map

**Yakun Wang** · 26 December 2026

[Paper (PDF)](critical-records/paper/main.pdf) · [TeX source](critical-records/paper/main.tex) · [Article and build instructions](critical-records/README.md) · [Lean proofs](critical-records/lean/Records.lean) · [Verification index](critical-records/verification.md)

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
