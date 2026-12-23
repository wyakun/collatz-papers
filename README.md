# Collatz papers

## First Descent from Shifted Powers under the Collatz Map

**Yakun Wang** · 23 December 2026

[Paper (PDF)](shifted-powers/paper/main.pdf) · [TeX source](shifted-powers/paper/main.tex) · [Article and build instructions](shifted-powers/README.md) · [Lean proofs](shifted-powers/lean/Collatz.lean) · [Verification index](shifted-powers/verification.md)

If a Collatz orbit ends above its start, how likely is it to have stayed above the start throughout? The paper compares these two events on the same dyadic block, derives their joint laws by parameter valuation and excess odd count, and gives a local criterion for polynomial starting values.

For the shift by two in odd degree, the survival probability at every positive time is exactly the fair-word probability. See [Corollary 7.7](shifted-powers/verification.md#r7-7) and its [Lean proof](shifted-powers/lean/Collatz/Boundary/OddShift.lean).

The [article directory](shifted-powers/) contains the manuscript, the dependency lock, the Lean audits for all 66 numbered statements and the [finite checks](shifted-powers/checks/). The [scope notes](shifted-powers/verification.md#scope) explain the hypotheses of the polynomial results and the limits of the formal verification.

## Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas, and provided feedback throughout. The core mathematical approach and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models then substantially extended these initial ideas, developed and drafted the mathematical proofs, formalized the main results in Lean, and prepared and revised the manuscript. All main results have been formally verified in Lean; the author has not independently checked every step of the informal proofs.
