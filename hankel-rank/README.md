# Finite Hankel Rank, Orbit Peaks, and Explicit Return Bounds for the Collatz Map

**Yakun Wang** · 30 December 2026

[Paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [Lean library](lean/CollatzRank.lean) · [Verification index](verification.md) · [Checks](checks/README.md)

The odd states of the shortcut orbit of $3$ begin $3,5,1,1,1$. The observations miss the peak $8$. What does their Hankel rank tell us about the omitted states? With consecutive data, how do we know when a recurrence fitted to a finite word will remain valid forever?

## Results

Write $n_0=x>0$, $n_{i+1}=n_i/2$ for even inputs and $n_{i+1}=(3n_i+1)/2$ for odd inputs. A word of length $L$ has central rank equal to the rational rank of $(v_{i+j})_{0\le i<L-d,\,0\le j\le d}$ for $d=\lfloor(L-1)/2\rfloor$.

* **First return.** For the rank $k$ of $n_0,\dots,n_N$, the conditions $N\ge k(k+3)/2$ and $2^{N-k+1}>(x+1)3^{k-1}$ suffice to recover the least preperiod $a$ and period $p$ from the kernel at width $k$. The first repetition occurs at $a+p\le2^k$. There is a [second test](verification.md#r1-1) for either of two weighted parity words of length $N$.
* **Period.** With $m=k-a$, the [state bound](verification.md#r8-2) is $\log p\le8\sqrt{\sqrt{2m}\log(2m)}$. It uses the [full period of every nontrivial shift difference](verification.md#r8-1). The [general bounds](verification.md#r1-2) also apply to the weighted words.
* **Missing peaks.** Let $0=t_0<\dots<t_M$ be shortcut times. Suppose each gap has at least $b\ge1$ steps and at most $b$ odd inputs, and the observed states have rank $r$. Then $n_j+1\le(x+1)^3 2^{20br}$ for **every** $j\le t_M$. The [sampled bound](verification.md#r1-4) has $19$ in place of $20$.
* **Limits of the tests.** The [rank gap](verification.md#r1-3) characterizes eventual periodicity for a fixed orbit. For $N\ge2$, [state rank one](verification.md#r9-1) is equivalent to $2^N\mid x$. For every $d=4s$ with $s\ge4$, a [weighted word](verification.md#r9-2) has rank $d$ at every length from $2d$ through $L=d(d+4)/8-2$, then rank $d+1$ at length $L+1$. These examples allow the start to vary.

The results leave open whether every positive start is eventually periodic and whether the only positive cycle is $1,2$.

## The least state

On a cycle of least period $p$ let $h$ count the even inputs, let $u$ be the least state and put $\ell_0=\lfloor\log_2 u\rfloor$. The observation after [Corollary 8.6](verification.md#r8-6) starts the sum in [Lemma 8.4](verification.md#r8-4) at $\ell_0$. For every positive integer $m$ with $p\mid hm$, put $j=(p-h)m/p$. The finite argument gives

$$
\sum_{i=0}^{p-1}\frac{1}{y_i}\le120(39/40)^{\ell_0},\qquad
0<m\log 2-j\log 3\le\frac{40m}{p}(39/40)^{\ell_0},
$$

where $y_0,\ldots,y_{p-1}$ are the cycle states. With the external estimate used in the corollary, this gives $p<40m^{5.116201}(39/40)^{\ell_0}$ for all sufficiently large $m$. The refinement is proved only in the text.

## Verification and external input

The Lean project is self-contained apart from its pinned Lean and Mathlib dependencies. All 25 numbered statements have Lean proofs in the sense described in the [index](verification.md#scope). Among these, [Corollary 8.6](verification.md#r8-6) alone uses [Bondareva, Luchin and Salikhov, Theorem 1](https://www.mathnet.ru/eng/cheb619). Its statement is the proposition [`BLS`](lean/CollatzRank/LogInput.lean), passed as a hypothesis. It gives the asymptotic improvement $p<40m^{5.116201}$ for weighted words at sufficiently large degree. No numerical threshold is claimed.

The finite return tests, both peak estimates, all explicit period bounds with numerical hypotheses, and the constructions in Section 9 are independent of this input. Given a monic kernel vector, [the proof of the recovery procedure](lean/CollatzRank/PrimeReduction.lean) checks each polynomial remainder test and proves that successive prime divisions terminate at the least period. The worked example for $x=3$ is [proved in Lean](lean/CollatzRank/WorkedExample.lean) and [recomputed with exact arithmetic](checks/examples.py).

## Building and checking

Use [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer. The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 and the [manifest](lean/lake-manifest.json) pins Mathlib and its dependencies. From this article directory, the following commands fetch the Mathlib cache, build the library, run the four Lean inspections and check the examples.

```sh
cd lean
lake exe cache get
cd ..
python checks/verify.py
```

A first build needs access to the dependencies. An existing installation with the matching packages and cache can skip the cache command. No other paper directory or Python package is required. Logs are written under `lean/.lake/audit/`. For a Lean-only run, use the following commands from `lean/`.

```sh
lake build
lake env lean Interfaces.lean
lake env lean Statements.lean
lake env lean Audit.lean
lake env lean Closure.lean
```

[Checks](checks/README.md) gives the test ranges and explains what each inspection verifies. To typeset the article, run the following from this article directory with a TeX distribution providing pdfLaTeX, Latin Modern and the packages in the preamble. The bibliography is included in the source.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Use of artificial intelligence

Yakun Wang initiated and directed this project. Drawing inspiration from the constructions of the hyperreal and surreal numbers, the author proposed retaining information about the arithmetic history of an integer under Collatz iteration. He also asked how the divisibility conditions on many iterates of a single integer could be combined in a smaller object. In particular, he proposed investigating determinants.

The results on finite Hankel rank, orbit peaks and return times emerged primarily through iterative discussions between the author and OpenAI's GPT-6.3, drawing in part on earlier material generated by GPT-6.2. The models substantially developed these ideas, worked out and drafted the mathematical proofs, formalized the results in Lean, and prepared and revised the manuscript. All 25 numbered mathematical results have been formally verified in Lean. For Corollary 8.6 alone, the verification is conditional on a theorem of Bondareva, Luchin and Salikhov on linear forms in logarithms. The author does not claim to have independently checked every step of the informal proofs.
