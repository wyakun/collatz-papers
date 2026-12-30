# Verification records

See the [reproduction commands](../checks/README.md) and [statement index](../verification.md). The files below document a build with Lean 4.36.0. The proof sources and the dependency versions are in [lean](../lean/).

## Formal verification

* [claims.tsv](claims.tsv) matches the 22 numbered mathematical statements to 406 distinct declarations. The hash for each statement covers the whole TeX environment with whitespace runs replaced by one space. [Main.lean](../lean/Audit/Main.lean) also identifies the complete TeX file.
* [modules.tsv](modules.tsv) lists all 110 article modules and the 33 TaoCollatz modules imported by the project. It records the number of visible declarations in each module, including generated ones, and the SHA256 digest of its UTF-8 source with LF line endings.
* [axioms.tsv](axioms.tsv) records the dependencies reported by `#print axioms` for the 1,923 names in the article inventory and the four upstream names at the interface. An empty axiom field means Lean reported no axioms. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
* [audit.txt](lean/audit.txt) summarizes the type, definition and axiom checks, including 121 separately written tests of the interface. [nanoda.txt](lean/nanoda.txt) records the replay of the 1,927 requested names with their dependencies. The batches share dependencies, so their declaration counts should not be added. Stream hashes identify the recorded exports. The reproducibility checks use the named roots, successful type checking and permitted axiom list.

Local builds may reuse the dependencies pinned in the [manifest](../lean/lake-manifest.json). For this run, Lake used local copies of Mathlib and the pinned TaoCollatz sources. The individual TaoCollatz source hashes are included to make the imported code identifiable. The repository contains the article sources, with no precompiled proof objects.

## Arithmetic checks

[rows.tsv](rows.tsv) gives one line per positive depth through seven. The columns after the depth are the energy, the increment ending at that depth, the full-resolution total variation distance, $S_n(\mathcal C_n)$, and two checksums. The checksums traverse residues in increasing order, starting at zero. Write each reduced fraction as its lowercase hexadecimal numerator, a slash, its lowercase hexadecimal denominator, and a single LF. The SHA256 is taken over this ASCII stream separately for $\rho_n$ and $r_n$.

The printed decimals are rounded to the nearest multiple of $10^{-12}$ with ties to even. All comparisons in [rows.py](../checks/rows.py) are exact. These rows illustrate finite identities. No extrapolation of the slope, either finite part or the logarithmic correction is used in the paper.

[phases.tsv](phases.tsv) reports the finite coefficients in [Corollary 1.6](../verification.md#r1-6). For each observed depth $k$ and extra depth $d$, it gives the number of distinct phases of positive mass, $\mathbb E_{k,d} X_k$, the minimum $L$ and supremum $U$ of the phase mean, and $\mathcal K^+_{k,d}/\phi(0)$ and $\mathcal K^-_{k,d}/\phi(0)$. The value `inf` denotes the tilted law. The [calculation](../checks/README.md#finite-coefficients-for-strict-cuts) uses rational intervals to certify the twelve displayed decimal places. The table gives no numerical error bound for replacing these values by their limits as $k$ tends to infinity.
