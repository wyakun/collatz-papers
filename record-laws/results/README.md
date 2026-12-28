# Verification results

*Critical Weights and the 2-Adic Dimension of Collatz Records* · 28 December 2026

[Hexagon v1](https://hexagonmath.org/2612.10504v1) · [Paper (PDF)](../paper/main.pdf) · [Article guide](../README.md) · [All six papers](../../README.md) · [Statement index](../verification.md) · [Build instructions](../README.md#building-and-checking)

All 33 numbered results have Lean proofs with the explicit inputs listed below where needed. The proofs of 21 of them use none of these inputs. Seven have both independent parts and parts using I. Four use I for their stated conclusion. Only [Corollary 7.3](../verification.md#r7-3) uses all three inputs.

| Input | What remains external | What Lean proves |
|---|---|---|
| [I](../lean/Weights/Arithmetic.lean) | Existence of a bounded array satisfying the two integer comparisons `Checked.gap` and `Checked.cap`. A witness was computed and checked outside Lean. | The implication from these comparisons to the strict potential inequality, the renewal estimates, critical moments and subsequent bounds. The [four-residue obstruction](../verification.md#r6-1) is independent of I. |
| [S](../../fourier-rees/lean/Collatz/Subspace/External.lean) and [L](../../fourier-rees/lean/Collatz/Separation/External.lean) | The stated Subspace Theorem specialization and linear form estimate from the companion work. | The [old-label loss and eventual decrease](../lean/Weights/Loss.lean). Only the latter also requires I. |

## Identifying a claim

1. Find its number in [verification.md](../verification.md). Each entry describes the hypotheses and points to the TeX and Lean sources.
2. [claims.tsv](claims.tsv) gives 609 links from the 33 statements to 592 distinct declarations. The line numbers in the last column refer to files relative to `record-laws/`. The statement digest uses the whitespace normalization in [verification_index.py](../checks/verification_index.py).
3. [axioms.tsv](axioms.tsv) lists the 1,458 named declarations of the article and 50 companion declarations checked individually. `explicit_input_names` records direct mentions in the type. `role` distinguishes assumptions, an equivalence and a conclusion. A blank field in the input column says nothing about the usual mathematical hypotheses of a general lemma. See [Contracts.lean](../lean/Audit/Contracts.lean) and the [actual types](lean/audit.txt).

Of the 44 named types mentioning I, 41 require I alone among the three inputs. `total_decrease` needs I, S and L. `Grid.direct_equivalence` characterizes I by the direct byte test and `Grid.packed_suffices` deduces I from the packed test. The one other type mentioning S and L is `old_estimate`.

## Proof checks

The article uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The union of axiom dependencies was `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | Scope |
|---|---|
| [Module compilation](lean/modules.txt) | A separate source tree was used to recompile the 130 article modules without their previous objects. For the 652 imported companion modules the sources and locks were compared before reusing compiled objects. |
| [Statement and axiom audit](lean/audit.txt) | 8,416 visible project declarations, 294 type and definition checks, 221 printed definitions and 1,508 individual axiom reports. The first lines also record the comparison of 3,128 Lake hashes against the regular build. |
| [Private declarations](lean/bodies.txt) | The separate scan of 11,372 project declarations follows dependencies through proofs, defined constants and constructors. |
| [Independent type checking](lean/nanoda.txt) | `leanexport` and Nanoda checked the roots and their dependencies in batches of 802 and 706. The dependency sets overlap. |
| [Header arithmetic](lean/packet.txt) | 232 Lean proofs check all 23,177 header values by kernel reduction. The test does not evaluate the array of witness values. |

The regular `lake build` and `lake env leanchecker --fresh -v Weights` both exited successfully. The revised manuscript compiled in three passes with pdfLaTeX and shell escape disabled. The final log reported 33 pages and no warnings.

The regular build and the isolated compilation produced the same statement and axiom reports after normalizing line endings and excluding the two lines specific to the Lake build. Their private declaration and header proof reports also agree. The [statement audit](../lean/Audit/Main.lean) records separate digests for the full TeX source and the 33 numbered statements.

## Numerical checks

Both platforms ran the same deterministic search. The checks vary the traversal, scaling, decoding and arithmetic. The saved reports below include the 128 high-row maxima. Text files are UTF-8 with LF endings. The full data streams are generated in memory and passed between programs.

| Calculation | Windows · MSVC | Ubuntu 22.04 · GCC 11.4 |
|---|---|---|
| Producer with reverse replay | [sharp_rate](windows/sharp_rate.txt) | [sharp_rate](ubuntu/sharp_rate.txt) |
| Separate byte reader | [integer_input](windows/integer_input.txt) | [integer_input](ubuntu/integer_input.txt) |
| Packed table | [compact](windows/compact.txt) | [compact](ubuntu/compact.txt) |
| Independent order by powers of two | [orbit](windows/orbit.txt) | [orbit](ubuntu/orbit.txt) |
| Reading the two actual streams | [stream](windows/stream.txt) | [stream](ubuntu/stream.txt) |

The direct table has 408,146,688 entries and minimum strict slack 35,000,000,000. The 22-bit representation stores 313,677,563 fields and has minimum slack 1,479,539,907. All 45,349,632 high-row comparisons passed for each representation. The two platforms agree on the digest of each stream and on every maximum. The generator also lists 408,500,982 entries including an auxiliary row of 354,294 values used only during search. The current readers validate the saved Windows `compact` and `orbit` reports. The `stream` driver records the digests after the reader exits.

The [short table check](../checks/tables.py) also verifies the opening comparison between the starts $3$ and $1$. The self-contained Python loop in Section 10 was run with assertions enabled for all 131 inputs. [Small tables, rounding, layout and precision](finite.txt) give additional arithmetic details.

The [interpolation values](scalar.txt) in Proposition 6.1 were checked independently by [integrating slope changes](../checks/independent/slopes.py). Both methods give a minimum slack of $157/8$ at $384$. This test concerns potentials subject to the particular strict inequality on all admissible states. It does not establish a minimum grid size.

## Rechecking the records

Run from `record-laws/` with Python 3.10 or later and the four sibling projects in place.

```sh
python -B checks/results.py
python -B checks/results_test.py
```

The first read-only check compares the two TSV indexes, source hashes, input names, header and batch inventories. It runs both exact methods for Proposition 6.1 and checks the saved numerical reports, including altered examples that must be rejected. It uses stored Lean output and the numerical summaries. The second checks the source lines and introduces six changes to the audit and forty changes to each stream report, in memory. All must be rejected. The full proof checks and witness computation are separate commands.

After [building](../README.md#building-and-checking), a new audit can be compared with the saved names, axiom lists and inputs. The example uses a POSIX shell for the UTF-8 redirection.

```sh
python -X utf8 -B checks/audit.py --all --show --artifacts > lean/.lake/new-audit.txt
python -B checks/results.py --index-only --compare lean/.lake/new-audit.txt
```

To recompute the witness, use the [full integer instructions](../checks/README.md) and the [independent readers](../checks/independent/README.md). Each search performs 198 sweeps. It needs several GiB of memory and can take more than 15 minutes. The verification relies on the final inequalities, independently of how a candidate is found.
