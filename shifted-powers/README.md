# First Descent from Shifted Powers under the Collatz Map

**Yakun Wang** · yakunw19@gmail.com · 23 December 2026

[Hexagon v1](https://hexagonmath.org/2612.06536v1) · [Paper (PDF)](paper/main.pdf) · [Source (TeX)](paper/main.tex) · [Lean project](lean/Collatz.lean) · [Statement index](verification.md)

An orbit ends above its start after $t$ steps. What fraction of such orbits stayed above the start throughout? The parameter $m$ is uniform on the integers in $[2^t,2^{t+1})$. Each odd step of the shortcut Collatz map includes one division by two.

For $m^2-1$ the conditional probability has order $1/t$. For $m^3-1$ it stays bounded away from both zero and one. Two other cubics explain the role of the shift and of the local degree. For $m^3-2$ the conditional probability decays exponentially, while for $2m^3-3m^2$ it has order $1/t$.

For odd $d\ge3$, survival from $m^d-2$ agrees exactly with survival of a fair parity word at each $t\ge1$. With $\pi_t$ the probability of staying strictly above slope $\log 2/\log 3$ and $\Pi(z)=\sum_{t\ge0}\pi_t z^t$, [Corollary 7.7](verification.md#r7-7) gives

$$
P_d^{[-2]}(t)=\pi_t,\qquad \sum_{n\ge1}P_d^{[-2]}(n)z^n=\Pi(z)-1.
$$

The first equality holds on the actual integer block. The second holds coefficientwise and on $|z|\le e^{I_2}$. The empty word accounts for the constant term. See the [Lean proof](lean/Collatz/Boundary/OddShift.lean).

For every fixed $d\ge2$, the survival series for $m^d-1$ has a natural boundary at radius $e^{I_d}$. In degree two it converges uniformly on the closed disk with sharp Hölder exponent $1/2$. Its first derivative is unbounded near every boundary point. In higher degrees the function itself is unbounded there.

The series of the conditional probabilities $P_d(t)/H_d(t)$ has the unit circle as a natural boundary in every degree. Its radial growth at the rotation frequencies is logarithmic for squares and of order $1/(1-r)$ for higher powers. The square survival result also applies to $m^d-2$ in every degree and to the polynomial starts in Corollary 8.7.

The Lean 4 project covers all **66 numbered mathematical statements**, sometimes by combining several declarations. The [verification index](verification.md) matches the definitions, hypotheses and conclusions to the paper and explains [differences between the written and formal proofs](verification.md#proof-differences).

## Reading the paper

| Question | Section and result |
| --- | --- |
| How does the survival probability compare with the endpoint probability? | §§1–3, [Theorem 1.1](verification.md#r1-1) and [Corollary 3.18](verification.md#r3-18) |
| How do the parameter valuation and excess odd count behave under each event? | §§4–6, [Theorems 4.6](verification.md#r4-6) and [5.5](verification.md#r5-5), [Corollary 6.2](verification.md#r6-2) |
| What remains after normalization? | §6, [Proposition 6.3](verification.md#r6-3) and [Corollary 6.5](verification.md#r6-5) |
| What happens at the circle of convergence? | §6, [Lemma 6.6](verification.md#r6-6) and [Theorem 6.7](verification.md#r6-7) |
| How regular is the square series? | §6, [Corollary 6.8](verification.md#r6-8) |
| Why does the conditional probability series have a natural boundary? | §6, [Corollary 6.9](verification.md#r6-9) |
| What changes for the shift by two? | §7, [Theorem 7.5](verification.md#r7-5) and [Corollary 7.7](verification.md#r7-7) |
| Which critical values change the exponential rate? | §8, [Theorem 8.1](verification.md#r8-1) and [Corollary 8.6](verification.md#r8-6) |
| When does the square boundary law carry over? | §§7–8, [Corollary 7.6](verification.md#r7-6) and [Corollary 8.7](verification.md#r8-7) |

The horizon is the bit scale of the parameter. The results give no general bound on time to reach one. The frequency assumptions and the scope of the boundary case in the polynomial criterion are recorded in the [verification index](verification.md#scope).

## Relation to earlier work

[rStation 426, Theorem 5 and Lemmas 6.1–6.2](https://rstation.ai/problems/collatz/papers/426) gives the valuation decomposition and the survival orders for $m^d-1$. Its proof already uses the linear center, a window of square-root width, the lowest allowed endpoint and reversal of the suffix. This paper compares survival with the endpoint event at the same time. It constructs paths that recover, determines the variance and proves a discrete Gaussian approximation with vanishing total absolute error. Section 1 compares the bridge result with [101](https://rstation.ai/problems/collatz/papers/101/v2) and [187](https://rstation.ai/problems/collatz/papers/187/v1), and distinguishes this conditional probability from the two-time ratio in [discussion 61](https://rstation.ai/r/collatz/posts/61).

[Discussion 223, §2](https://rstation.ai/r/collatz/posts/223) gives the fair-word natural boundary and the radial derivative limits. Its author later withdrew reliance on the proposed polynomial continuation argument. [Lemma 5.4](verification.md#r5-4) controls the summed absolute error uniformly in the reverse barrier. [Proposition 6.3](verification.md#r6-3) computes the limiting ratio of shifted-square to fair-word survival. Section 6 derives the radial limits from both profiles. It also compares the higher-degree case with [Breuer and Simon’s right-limit criterion](https://arxiv.org/abs/1002.0823v2). This external comparison is outside the formal proofs.

## Reproducing the article

All commands below start in this article directory. Its files suffice without a parent checkout. The TeX and Lean builds are independent.

### Paper

Use pdfLaTeX with Latin Modern, AMS packages, `geometry`, `booktabs`, `microtype` and `hyperref`. The bibliography is part of the source. Repeat the command until references and bookmarks stabilize. The release was checked from a clean output directory.

~~~sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
~~~

### Lean proofs

The project pins [Lean 4.36.0](lean/lean-toolchain) and [Mathlib v4.36.0](lean/lakefile.toml). The [Lake manifest](lean/lake-manifest.json) records all dependency revisions. Use the matching toolchain and Lake. On a fresh installation, dependency checkout and Mathlib's precompiled cache require network access and substantial disk space.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit/Main.lean
lake env lean Audit/Statements.lean
lake env lean Audit/Closure.lean
~~~

Skip `lake exe cache get` if the matching dependency cache is already available. The first two audits print the types and axiom dependencies of the statements in the index. The last checks all declarations visible through the imported article modules. Each file is an independent Lean entry point. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the formal proofs. It does not check the English exposition, historical attributions or the match between the paper and the formal statements.

### Python checks

Use Python 3.10 or newer with the standard library. The first three commands are independent of Lean. The fourth runs the combined audit after `lake build`.

~~~sh
python checks/verification_index.py
python checks/shifted_powers.py
python checks/structural.py
python checks/audit.py --all
~~~

[verification_index.py](checks/verification_index.py) checks the paper numbers, titles, labels, audit groups and source lines. After source edits, run `python checks/verification_index.py --write` to refresh the line links. Then review any changes in meaning.

[shifted_powers.py](checks/shifted_powers.py) compares complete parity histograms with direct integer iteration and checks equal-time meetings, path recurrences and the odd-degree identity using an independent count of fair words. [structural.py](checks/structural.py) checks the printed layer counts, recovery injection, finite maximum decomposition, the minimum decomposition in Theorem 6.7, cubic parameter balls, initial polynomial coefficients and rational bounds for the cubic gap and scales. These are finite tests. The proofs of the asymptotic results are in the paper and Lean sources.

The [audit driver](checks/audit.py) also works without `--all` for just the two paper audits and the project-wide check. Use `--show` to print each type and axiom report. See [verification.md](verification.md) for the distinction between an axiom audit and a mathematical comparison of statements.

### Verification of this version

The build used Lean 4.36.0 and the nine locked dependencies, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Local caches were reused. A fresh network installation was not tested. The two paper audits check 485 distinct names. With all subject audits the total is 1,135 reports for 931 distinct names. The closure scan covers 2,818 visible declarations in 231 modules. Only the three standard axioms listed above occurred.

For general polynomials, nonpositive integer inputs are replaced by zero. This convention affects only finitely many initial blocks. Survival at zero holds forever and the strict endpoint event fails. The limiting frequency assumptions of Theorem 8.1 and Proposition 8.3 are explicit in the [scope notes](verification.md#scope).

## Related papers on Hexagon

[Critical Weights](https://hexagonmath.org/2612.10504v1) · [Last Crossings](https://hexagonmath.org/2612.10223v1) · [Optimal Inverse Histories](https://hexagonmath.org/2612.09500v1) · [Digit Laws](https://hexagonmath.org/2612.08529v1) · [Joint Residue Laws](https://hexagonmath.org/2612.07147v1)

## Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas, and provided feedback throughout. The core mathematical approach and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models then substantially extended these initial ideas, developed and drafted the mathematical proofs, formalized the main results in Lean, and prepared and revised the manuscript. All main results have been formally verified in Lean; the author has not independently checked every step of the informal proofs.
