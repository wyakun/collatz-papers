# Exact Collision Energy and Increment Asymptotics for the Ternary Syracuse Law

**Yakun Wang** · 30 December 2026

[Paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean statements](lean/Energy.lean) · [Verification index](verification.md) · [Checks](checks/README.md) · [Results](results/README.md)

In [Avitia's collision experiment](https://rstation.ai/problems/collatz/papers/434), two independent lists of division exponents can produce the same Syracuse offset modulo $3^n$. How much does that agreement reveal about their histories? For the lowest digit at every positive depth, conditioning on equal offsets gives the same law as conditioning on equal lists. At full resolution the total variation distance between these laws tends to one. The [first two rows](lean/Energy/Small.lean) already illustrate the change.

| Depth $n$ | Energy $\mathcal C_n$ | Increment $\Delta_{n-1}$ | Distance $V_{n,n}$ |
|---:|---:|---:|---:|
| 1 | $5/3$ | $2/3$ | $0$ |
| 2 | $15/7$ | $10/21$ | $272/2457$ |

## Results

Write $\rho_n(x)=3^n\Pr(Y\equiv x\bmod 3^n)$ for the density of the Syracuse offset. Integrals use Haar probability on all of $\mathbb Z_3$. The density $r_m$ comes from replacing the gap probabilities $2^{-e}$ by $3\cdot 4^{-e}$. The observed digits are the low $m$ digits of the common residue, with $0\le m\le n$.

* [Theorem 1.1](verification.md#r1-1) gives $\mathcal C_n=\int\rho_n^2=\mathcal D n+\mathcal D_0+O_A((n+1)^{-A})$. The increment $\Delta_n$ is the primitive Fourier energy at level $n+1$. It tends to $\mathcal D$ with the same error. The proof identifies the critical tail constant and two finite parts of the limiting density.
* [Theorem 1.2](verification.md#r1-2) tracks the square of $\rho_{j+1}-\rho_j$ under the tilted transfer operator. It gives a two-term expansion of the projected energy in $L^1$ with an error rapid in $n-m$, uniformly in $m$.
* [Theorem 1.3](verification.md#r1-3) determines the size of the correction to the first-order formula $V_{n,m}\sim m/n$. Uniformly for $n\ge m\to\infty$, one has $m-nV_{n,m}\asymp\log m$. A single function of $\mathcal C_m$ gives the correction to $\mathcal C_n V_{n,m}$ up to every inverse power of $\log m$. The exact coefficient of $\log m$ remains open without further assumptions.
* [Theorem 1.4](verification.md#r1-4) gives a two-term Gaussian approximation to the upper energy of the row. Under collision weighting, $\log\rho_n/n$ tends in law to the uniform distribution on $[0,\mu]$, where $\mu=\log 3-\tfrac43\log 2$. The theorem determines both the $n^{-1/2}$ and $n^{-1}$ terms of the Kolmogorov distance.
* [Theorem 1.5](verification.md#r1-5) samples a cell with weight proportional to $(\rho_{n+1}-\rho_n)^2$ and observes $\log\rho_m$ there. The Kolmogorov distance after centering and scaling is $\mathcal K_{n-m}/\sqrt m+O(m^{-1})$ uniformly for $n\ge m\ge1$. A lattice correction identifies the positive coefficient. The theorem also gives a two-term expansion after Gaussian smoothing. Both formulas include the tilted limit.
* [Corollary 1.6](verification.md#r1-6) gives the expansion for each sign separately. The excess of the strict upper tail over the Gaussian tail eventually dominates its shortfall if the limiting centered mean $\xi_d$ exceeds $1/12$. This holds in the tilted limit and for all sufficiently large finite $d$.

[Proposition 6.1](verification.md#r6-1) gives a uniform upper bound of $12.692715$ for $(m-nV_{n,m})/\log m$ at large $m$. The density at $\theta=110539/200000$ from [cassian_mahler, Theorem 2(2)](https://rstation.ai/problems/collatz/papers/422) raises the lower bound to $6.03949$. Densities along a sequence from below tending to the entropy threshold $\theta_*$ would give a limit between $12.692714$ and $12.692715$. The one density result used for the lower bound does not supply that sequence.

[Theorem 6.2](verification.md#r6-2) sharpens the upper bound without a density hypothesis. With $I_*=(\log 4)/\theta_*-2\log 3$ and $s_*=-\log(1-\theta_*)/\log 4$, it gives

$$
m-nV_{n,m}\le \frac{\log m-\tfrac{3}{2s_*}\log\log m}{I_*}+O(1)
\qquad(n\ge m\ge2).
$$

Whether the coefficient of the double logarithm is optimal remains open.

The two signs are already visible in a [calculation at finite depth](results/phases.tsv). At $k=2$ the six nonzero cells fall into two groups. The numerators $2,4,8,16$ of $7\rho_2$ have one phase and $11,22$ have the other. Each group jumps at a single cut. Here are the coefficients divided by $\phi(0)$, rounded to six places.

| Weight at $k=2$ | $\mathcal K^+_{2,d}/\phi(0)$ | $\mathcal K^-_{2,d}/\phi(0)$ |
|---|---:|---:|
| Increment at $d=0$ | 2.117468 | 0.087991 |
| Tilted law | 2.172312 | 0.087384 |

These are finite coefficients. The theorem supplies no numerical bound on the depth needed for a given precision in the limit.

Section 1.6 compares the scalar estimates and first-order laws with prior work.

## Individual residues

Write $W_n=\rho_{n+1}-\rho_n$. How much of $\Delta_n$ can come from $K$ cells, even if we pick them after seeing the row? At the end of Section 1 we use [Lemma 4.1](verification.md#r4-1) to show that for any such set $S$ modulo $3^{n+1}$,

$$
3^{-(n+1)}\sum_{x\in S} W_n(x)^2\ll K(n+1)(4/5)^n.
$$

For polynomially many cells the contribution is exponentially small. The energy asymptotic alone gives no control of the sign of an increment along a specified positive integer orbit. This deduction is proved only in the text.

## Building and checking

The project builds independently of the other papers in this repository. It uses [Lean 4.36.0](lean/lean-toolchain), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [Trevor Morris's TaoCollatz](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096). Use the included [Lake manifest](lean/lake-manifest.json). The initial build needs access to these dependencies and the Lean toolchain. With Elan, Git and Python 3.11 or newer, run the following commands from this directory.

```sh
python -B checks/rows.py
python -B checks/phases.py
python -B checks/verification_index.py
cd lean
lake exe cache get
lake build
lake env python -B ../checks/audit.py --all
lake env python -B ../checks/nanoda.py
```

The cache command retrieves prebuilt Mathlib dependencies. It can be omitted if they are already available. The last command is an optional second type check using Nanoda. The [verification index](verification.md) points from each of the 22 numbered results to its Lean proof. See the [audit instructions](checks/README.md) for shorter checks and the [verification records](results/README.md) for the scope of each report.

The proof of Tao's fine-scale mixing theorem is imported from Morris's project. [The interface](lean/Energy/Tao.lean) identifies its finite masses with the rows in this paper. The [infinite series](lean/Energy/Adic/Series.lean) and the [two conditioning events](lean/Energy/Adic/Tilted.lean) are also formalized. [The increment tests](lean/Energy/Increment/Integral.lean) are proved equal to Haar integrals. Theorems 1.1–1.5, Corollary 1.6 and Theorem 6.2 use no unproved estimate or computational certificate. For Proposition 6.1, Lean proves the upper bound, the two implications and the rational intervals for the logarithmic constants. The [density hypothesis](lean/Energy/Entropy/Density.lean) of the numerical application is explicit. Lean [identifies it with absolute continuity](lean/Energy/Entropy/Law.lean) of the infinite series under the indicated independent geometric gaps. The proof of absolute continuity at this parameter is external.

The [TeX source](paper/main.tex) contains the bibliography. To typeset the paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` in `paper/` until the references are stable.

## Use of artificial intelligence

Yakun Wang initiated and directed this project. Drawing inspiration from the constructions of the hyperreal and surreal numbers, the author proposed retaining information about the arithmetic history of an integer under Collatz iteration. He also proposed studying energy through collections of trajectories and constructing competing histories by redistributing divisions by two while preserving the endpoint.

The analysis of collision energy and its increments emerged primarily through iterative discussions between the author and OpenAI's GPT-6.3, drawing in part on earlier material generated by GPT-6.2. The models substantially developed these ideas, worked out and drafted the mathematical proofs, formalized the results in Lean, and prepared and revised the manuscript. All 22 numbered mathematical results have been formally verified in Lean, using Trevor Morris's formalization of Tao's fine-scale mixing theorem. One numerical application of Proposition 6.1 additionally relies on an external result on absolute continuity, taken as an explicit hypothesis in Lean. The author does not claim to have independently checked every step of the informal proofs.
