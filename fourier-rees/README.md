# Joint Residue Laws for Collatz Words and Two Conjectures of Rees

**Yakun Wang** · yakunw19@gmail.com · 24 December 2026

[Hexagon v1](https://hexagonmath.org/2612.07147v1) · [Paper (PDF)](paper/main.pdf) · [Source (TeX)](paper/main.tex) · [Lean project](lean/Collatz.lean) · [Statement index](verification.md) · [Internal blocks](blocks.md)

Prescribe $s$ successive division exponents of the odd Collatz map $\mathrm{Syr}(x)=(3x+1)/2^{v_2(3x+1)}$. Let $N_{\ast}$ be the least positive odd realization, let $y=\mathrm{Syr}^s(N_{\ast})$, and let $T$ be the shortcut map with one division by two at an odd step. Once part of $N_{\ast}$ is known, how much can we predict about the next parity word?

For either sampling law below, **every individual word** $\omega$ of length $m$ has the conditional probability

```math
 \mathbb P\big((T^iy\bmod 2)_{1\le i\le m}=\omega\mid E\big)
       =2^{-m}\big(1+O_{\epsilon,A}(s^{-A})\big).
```

The first bit is read at $Ty$, since $y$ itself is odd. We can condition on $N_{\ast}\bmod 3^h$, the parity correction and a real window of length $2^{-q}$ in one of the two normalized canonical coordinates. The precision requirement is $h\log_2 3+q+1+m\le vs$. For fixed $\epsilon,A>0$, some $v>0$ works uniformly at large $s$. [Corollary 1.4](verification.md#r1-4) also covers conditioning on the starting class alone. The Lean theorem [`Collatz.Precision.Conclusions.joint_predictions`](lean/Collatz/Precision/CommonWidth.lean#L95) gives a single width and error constant for both choices, including the waiting-time estimates of [Corollary 8.4](verification.md#r8-4).

The exponents are either independent positive geometric variables of mean $\mu\ge1+\epsilon$, or a uniform composition of $S\ge(1+\epsilon)s$ into $s$ positive parts. Both $\mu$ and $S/s$ may grow with $s$ without any upper bound.

## Why the three pairs matter

The composition $(2,2,1)$ specifies the five shortcut bits $10101$ followed by another one. Its three pairs are

| Interpretation | Start | End | End modulo $8$ |
| --- | ---: | ---: | ---: |
| Unreduced digit sums $(Z,W)$ | 65 | 56 | 0 |
| Canonical shortcut representatives $(n,u)$ | 1 | 2 | 2 |
| Least odd realization and odd endpoint $(N_{\ast},y)$ | 33 | 29 | 5 |

The canonical start $1$ gives an even value after five steps. The required odd endpoint occurs on $33,25,19,29$. [Lemma 2.1](verification.md#r2-1) separates the common carry from the parity correction $j$, which is 1 when $u$ is even and 0 otherwise. In general $(N_{\ast},y)=(n,u)+j(2^S,3^s)$, so the two available real coordinates are $n/2^S$ and $u/3^s$.

[Theorem 1.3](verification.md#r1-3) gives the main term $1/(3^h2^{p+q})$ for a prescribed class at each end and a real window in one coordinate. For the actual pair the endpoint class must be odd, $p\ge1$ and the correction is specified. Summing over both corrections doubles the main term. The unreduced sum $W$ has a separate law on **all** classes modulo $2^p$. [Corollary 8.2](verification.md#r8-2) gives both push-forward bounds asked for in [Rees, Conjectures 1 and 4.1](https://arxiv.org/abs/2404.12279v2).

## The two questions of Rees

In [Conjecture 1](https://arxiv.org/pdf/2404.12279v2#page=3) and [Conjecture 4.1](https://arxiv.org/pdf/2404.12279v2#page=17) of Rees, the same positive geometric gaps enter two different tests. Fix $\epsilon,c_{\ast}>0$. A single $w>0$ works for every $\mu\ge1+\epsilon$, $s\ge1$, $0\le p\le ws$ and $c_1\ge c_{\ast}$. Write $P=2^p$.

| Test | Bound | Proof |
| --- | --- | --- |
| The odd iterate $y$ belongs to a set $D$ modulo $P$ | $\mathbb P(y\bmod P\in D)\le4\vert D\vert/P$. Here $w$ can be chosen independently of $c_{\ast}$. | [Theorem 1.1](verification.md#r1-1) and [Corollary 8.2](verification.md#r8-2) |
| The signed digit sum (4.1.1) is $b$ modulo $P$ | Its probability differs from $1/P$ by at most $c_1/P$. | [Lemma 2.1](verification.md#r2-1) and [Theorem 1.2](verification.md#r1-2) |

The digit test is precisely $W\bmod P$. Since $y-W=(j-c)3^s$ with $j\in\lbrace 0,1\rbrace$ and $0\le c<s$, at most $s+1$ translates of $D$ suffice. With digit tolerance one this gives $2(s+1)\vert D\vert/P\le4s\vert D\vert/P$. The direct endpoint estimate removes the factor $s$. Both bounds also hold for the fixed-total sampling law. A small linear band suffices for [Rees’s Lemma 4.4](https://arxiv.org/pdf/2404.12279v2#page=19). The paper makes no claim about Conjectures 2 or 4.5.

The Lean theorem [`Collatz.Precision.Geometric.push_forwards`](lean/Collatz/Precision/Geometric.lean#L68) gives both probabilities as sums of product weights. [`Collatz.Precision.Geometric.least_start`](lean/Collatz/Precision/Geometric.lean#L27) tests each valuation on the actual orbit. [`Collatz.Precision.Geometric.digitSum_eq`](lean/Collatz/Precision/Geometric.lean#L58) identifies the signed digit sum using the suffix lengths. [`Collatz.Precision.endpoint_of_digits`](lean/Collatz/Precision/CarryBound.lean#L71) proves the translate bound without a Diophantine input.

## Reading the paper

| Question | Where to start |
| --- | --- |
| Which moduli and which intervals can be specified together? | [Theorems 1.1–1.3](verification.md#r1-1), [Corollary 1.4](verification.md#r1-4) and [Theorem 1.5](verification.md#r1-5) |
| How do adjacent exchanges give a usable sum over frequencies? | [Theorem 2.4](verification.md#r2-4), [Lemmas 2.5–2.6](verification.md#r2-5), §§3–6 |
| What supplies uniformity for unbounded means? | [Proposition 5.5](verification.md#r5-5), [Proposition 6.7](verification.md#r6-7) and [Lemma 8.1](verification.md#r8-1) |
| What survives conditioning inside a longer word? | [Proposition 6.8](verification.md#r6-8), [Corollary 6.9](verification.md#r6-9), [Corollary 6.10](verification.md#r6-10) and the [finite lemmas for several blocks](blocks.md) |
| How does the unreduced sum retain the carry? | [Lemma 2.1](verification.md#r2-1), [Section 7](verification.md#7-raw-characters) and [Corollary 8.2](verification.md#r8-2) |
| What follows for the actual odd trajectory? | [Corollaries 8.3–8.5](verification.md#r8-3) on joint classes, waiting times and simultaneous decrease |
| What can be counted among actual integers? | [Theorem 8.6](verification.md#r8-6) and [Corollary 8.7](verification.md#r8-7) on translated intervals with prescribed flanking words |
| How large could the widths be? | [Proposition 8.8](verification.md#r8-8) |

For example, under either conditioning in Corollary 1.4 the next $j$ exponents have total variation distance at most $Cs^{-A}+(9/10)^m$ from independent geometric gaps of mean two when $4j\le m$. The decrease estimate controls a whole range of future times. These statements concern the given sampling laws. They give no convergence theorem for individual starting integers, and the positive widths are ineffective.

### Two applications to free blocks

[Corollary 6.10](verification.md#r6-10) permits any first letter in a block of fixed weight and compact density. Inserting a one maps the sample bijectively to a fixed-first-letter sample. The original Fourier coefficient at $k$ is recovered in modulus at frequency $3k$. The [block guide](blocks.md#a-free-first-letter) explains the exact shift and how to use a block in a sequence of tests.

[Theorem 8.6](verification.md#r8-6) counts integers $x\in[X,X+L)$ with exactly $s$ odd inputs during $S$ steps, $x\equiv a\bmod 3^h$ and $T^Sx\equiv b\bmod 2^p$. Write $K=3^h2^p$. For $X\ge0$, $L>0$, $S\ge(1+\epsilon)s$ and $K\max(1,2^S/L)\le2^{vs}$ the count is

```math
 \binom{S}{s}\frac{L}{2^S K}\big(1+O_{\epsilon,A}(s^{-A})\big).
```

Requiring an odd start multiplies the main term by $s/S$. This result uses the full range of totals, including sparse ones. To remove the first-bit restriction, [`Collatz.IntegerWindow.split_class`](lean/Collatz/IntegerWindow/Predecessor.lean#L53) and [`Collatz.IntegerWindow.predecessor_count`](lean/Collatz/IntegerWindow/Predecessor.lean#L135) convert three refined ternary classes into odd-start counts. [Corollary 8.7](verification.md#r8-7) permits prescribed parity words before and after this middle block.

## External inputs

The main Lean results take **two external Diophantine theorems** as explicit inputs. The project formalizes their statements but does not prove them. Each is a named proof parameter, and neither is installed as an axiom.

1. **S23.** [`Collatz.Subspace.External.Schlickewei23`](lean/Collatz/Subspace/External.lean#L38) is a specialization of Schlickewei's Subspace Theorem as stated in [Bilu, *Astérisque* 317 (2008), exposé 967, Theorem 2.3, p. 4](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). Use the forms $X,X-Y$ at infinity and $X,Y$ at the places $2,3$, with exponent $1/r$. The Lean statement uses arbitrary dividing powers of the two primes and clears denominators. It returns finitely many rational lines. [`Collatz.Subspace.External.schlickewei23_product`](lean/Collatz/ExternalForms.lean#L97) proves equivalence with the product of the six absolute values, using Mathlib’s `padicNorm` at both finite places and a finite set of rational slopes. [Lemmas 6.1–6.2](verification.md#r6-1) prove the frequency separation from that input.
2. **BLS.** [`Collatz.Separation.External.BLS`](lean/Collatz/Separation/External.lean#L25) states the large-height bound from [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://www.mathnet.ru/eng/cheb619). For integers $a,b,c$ with $H=\max(|a|,|b|)$ sufficiently large, the absolute value of $a\log 2+b\log 3+c$ exceeds $H^{-4.116201}$. The inclusive threshold in the paper and the strict threshold in the input are equivalent by [`Collatz.Separation.External.bls_threshold`](lean/Collatz/ExternalForms.lean#L23). Only $c=0$ is used. [`Collatz.MarkSpacing.from_bls`](lean/Collatz/MarkSpacing/Dilation.lean#L24) proves the all-height weakening with exponent five used in [§4](verification.md#r4-10).

[`Collatz.SparseMoment.band`](lean/Collatz/SparseMoment/Main.lean#L26) derives the positive exchange estimate from these two inputs. The [scope notes](verification.md#scope) distinguish finite results, intermediate reductions, and conclusions using one or both inputs. In particular the joint window, the conditional law on words, the future orbit estimates, the interval counts and the three block results take no further analytic input. The [finite lemmas for successive tests](blocks.md#several-successive-tests) use their displayed local hypotheses.

## Building and checking

This is a standalone Lake project. Use the pinned [Lean toolchain](lean/lean-toolchain) and [dependency lock](lean/lake-manifest.json). Run the following from this directory. When the matching Mathlib cache is already present, skip `lake exe cache get`.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit/Main.lean
lake env lean Audit/Statements.lean
lake env lean Audit/Definitions.lean
lake env lean Audit/Blocks.lean
lake env lean Audit/Closure.lean
cd ..
~~~

The [main audit](lean/Audit/Main.lean) and [supporting statements](lean/Audit/Statements.lean) have paired `#check` and `#print axioms` commands in paper order. The [definition audit](lean/Audit/Definitions.lean) exposes the predicates and the [closure check](lean/Audit/Closure.lean) inspects the axiom dependencies of visible article declarations, including generated ones. It checks the outer binders of 28 principal conclusions for the expected positive parameters and two external inputs. It also checks both input definitions against their expanded formulas by definitional equality. The binder check complements a mathematical reading of the definitions and conclusions.

For the article run the following with pdfLaTeX. The bibliography is in the TeX source.

~~~sh
cd paper
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
cd ..
python -B checks/verification_index.py --aux paper/main.aux
~~~

The optional `--aux` check compares the 58 statement numbers and labels with the compiled TeX output. The Python checks require Python 3.10 or later and use only its standard library. Run with assertions enabled.

~~~sh
python -B checks/verification_index.py
python -B checks/fourier_rees.py
python -B checks/averaging.py
python -B checks/joint_window.py
python -B checks/conditional.py
python -B checks/future.py
python -B checks/blocks.py
python -B checks/audit.py --all
~~~

- [fourier_rees.py](checks/fourier_rees.py) checks the three pairs, digit identities, carry translates, exchanges and finite estimates. It enumerates all 16,383 words with a first one through length 14, checks the odd realization by direct iteration, and tests precisions 0 through 8 on these and 180 longer words.
- [averaging.py](checks/averaging.py) checks the order of the averages in Sections 4–7 using integer counts and exact fractions. It compares each first-crossing event with every short suffix, checks boundary losses for sliding starts, tests the moment bound with the actual entering counts and enumerates orientations with the mask held fixed.
- [joint_window.py](checks/joint_window.py) compares the CRT lifts and interval counts with direct integer iteration.
- [conditional.py](checks/conditional.py) checks the cosine products and rotated tests. It uses an explicit floating-point tolerance for the complex phases. [future.py](checks/future.py) checks waiting-time atoms, probability comparisons and the deterministic descent inequalities. [blocks.py](checks/blocks.py) uses exact fractions for internal rotations and successive weighted tests.
- [verification_index.py](checks/verification_index.py) checks the numbers, titles, labels, audit groups and source lines. Use `--write` to refresh the line links after edits and then check the mathematical correspondence.
- [audit.py](checks/audit.py) runs the two paper audits and the closure check. Add `--all` for the topic audits, the definition printouts and every indexed named declaration. Add `--show` to inspect every type and axiom report.

### Verification of this version

The [statement index](verification.md) covers all **58 numbered mathematical statements**. A statement may use several results or individual steps of a formal proof. The two paper audits cover 427 distinct names. The full audit produced 2,776 axiom reports for 2,697 distinct names. The closure check examined 3,767 visible declarations from 471 article modules, including generated declarations. The index check verified 58 TeX locations, 58 audit locations and 528 Lean source links across the three guides.

The closure audit permits only `propext`, `Classical.choice` and `Quot.sound`. The axiom report does not list the two external Diophantine theorems because the proofs take them as explicit inputs.

The build used Lean 4.36.0 and all nine locked revisions, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Existing dependency caches were reused. A fresh network installation was not tested.

## Related papers on Hexagon

[Critical Weights](https://hexagonmath.org/2612.10504v1) · [Last Crossings](https://hexagonmath.org/2612.10223v1) · [Optimal Inverse Histories](https://hexagonmath.org/2612.09500v1) · [Digit Laws](https://hexagonmath.org/2612.08529v1) · [First Descent](https://hexagonmath.org/2612.06536v1)

## Use of artificial intelligence

Yakun Wang initiated and directed the project, contributed preliminary mathematical ideas, and provided feedback throughout. The core mathematical approach and some of the main results emerged through iterative discussions between the author and OpenAI's GPT-6.2 and GPT-6.3 models. The models then substantially extended these initial ideas, developed and drafted the mathematical proofs, formalized the main results in Lean, and prepared and revised the manuscript. All main results have been formally verified in Lean, with two external Diophantine theorems as explicit inputs. The author has not independently checked every step of the informal proofs.
