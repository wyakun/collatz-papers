# Reproducing the checks

The [paper](../paper/main.tex) and [proof index](../verification.md) are the starting points for comparing the mathematics. Run the Python commands with Python 3.11 or newer. The scripts use its standard library. All commands here start in `collision-energy/` unless otherwise indicated.

## Exact finite rows

```sh
python -B checks/rows.py
```

[rows.py](rows.py) constructs both density rows through depth seven. At each depth the recursion follows the doubling cycle on the units, then divides by the geometric denominator. It checks the cycle length and closure. Through depth five a second calculation pushes each residue forward under the affine maps, summing the probabilities of all gaps in each congruence class.

The checks use integer arithmetic and rational fractions. They test the total mass, support, consistency, the squared increments, the ordered interaction with its factor $2/3$, the signed transport error, the projected square decomposition at every lower depth, and the overlap identity. At all 28 pairs $0\le m\le j<7$ they verify $E_m W_j^2\le\Delta_{j-m}\rho_m^2$, the normalization of the projected increment law, and equality of the height masses before and after projection. Each row undergoes six tests of the cap and the strict upper cut, including two tests at row entries. The thresholds can coincide. At depths one and two the script also checks the exact fractions in the [worked example](../README.md). The [output table](../results/rows.tsv) rounds the four displayed quantities to twelve decimal places after the equalities have been checked.

For the separate primitive Fourier check through depth five, put $M=3^n$. The sum of characters with frequency prime to $3$ at a difference $v$ equals

$$
M\,\mathbf 1_{M\mid v}-(M/3)\,\mathbf 1_{M/3\mid v}.
$$

The script applies this kernel to the two probability masses in each ordered pair. No approximate complex arithmetic is involved. The finite calculations do not enter the proofs of the asymptotic results.

## Finite coefficients for strict cuts

```sh
python -B checks/phases.py
```

[phases.py](phases.py) evaluates [Corollary 1.6](../verification.md#r1-6) for the 28 projected increments and for the tilted law through depth seven. The [table](../results/phases.tsv) gives both one-sided coefficients divided by $\phi(0)$. It uses integer comparisons to classify phases, including exact ties.

At a cell of positive weight write $\rho_k(2/3)^k=2^n\theta$ with $1\le\theta<2$. Then $X_k=k/2+(3/2)(n+\log_2\theta)$. At the phase $(3/2)\log_2 t$ with $t$ among the observed significands, the right limit is

$$
k/2+(3/2)\big(\log_2 t+\mathbb E n+\Pr(\theta>t)\big).
$$

The left limit replaces $>$ by $\ge$. Sorting the rational significands and summing the masses of the groups gives both limits. Through $k=4$ a second calculation at each jump compares every cell directly with the cut using integer powers of two.

To bound $\log t$ set $z=(t-1)/(t+1)$. Sum $2z^j/j$ over odd $1\le j<57$, rounding each operation outwards. The omitted series is at most $2(1/3)^{57}/(57(1-1/9))$. The same calculation at $t=2$ bounds the denominator in $\log_2 t$. For these rows $L\ge0$, and the negative coefficient divided by $\phi(0)$ equals $(5/6)\exp(-(3+6L)/5)$. The script encloses this exponential by dividing its argument by 16, using alternating sums of degrees 19 and 20 and raising to the sixteenth power. For each displayed decimal, the enclosing interval lies strictly inside a single rounding cell of width $10^{-12}$. The script checks finite rows only. The asymptotic error constants are unspecified.

## Types, definitions and axioms

```sh
python -B checks/project.py
python -B checks/verification_index.py
cd lean
lake exe cache get
lake build
lake env python -B ../checks/audit.py --all
```

[project.py](project.py) reads the dependency pins, checks the import graph and inventories explicitly named theorems, lemmas, definitions, abbreviations, inductive types, structures and instances. The inventory includes both scoped instances in [Haar.lean](../lean/Energy/Adic/Haar.lean). Anonymous instances and generated declarations are covered by the separate check of visible constants in [Closure](../lean/Audit/Closure.lean). [verification_index.py](verification_index.py) checks the order of the numbered statements and reproduces the [index](../verification.md), [statement table](../results/claims.tsv) and two generated Lean files in memory. It checks them against the distributed copies. The correspondence between formulas and declaration names is specified by hand.

After the build, [audit.py](audit.py) compares the source inventory with the modules in the Lean environment. It runs the interface checks, prints selected declarations, and pairs `#check` with `#print axioms`. The default audit covers the index and the interface declarations. Use `--all` for every declaration in the source inventory and `--show` to display the full Lean output. The complete audit checks the [axiom reports](../results/axioms.tsv) and [module table](../results/modules.tsv).

To inspect individual checks directly, run any of the following commands from `lean/`.

```sh
lake env lean Audit/Main.lean
lake env lean Audit/Definitions.lean
lake env lean Audit/Contracts.lean
lake env lean Audit/Closure.lean
```

* [Main](../lean/Audit/Main.lean) lists proof types and axiom dependencies by numbered result.
* [Definitions](../lean/Audit/Definitions.lean) displays selected definitions and instances, including the imported distribution of the finite Syracuse sum, and checks the statement of the mixing theorem.
* [Contracts](../lean/Audit/Contracts.lean) checks formulas and normalizations by elaborating separate Lean statements. For instance it checks which gap probability is squared and the sign of the strict-tail correction in the second term of the Kolmogorov distance.
* [Closure](../lean/Audit/Closure.lean) inspects visible constants in the article and imported TaoCollatz modules. It follows axiom dependencies transitively, and traces occurrences of `Mixing`, `PairMoment` and `CriticalTail` in result types through definitions in those modules. Of these three, only the conclusion `Results.moments : PairMoment` is allowed. The same check requires `Entropy.HasDensity` in exactly `Results.entropy_lower`, `Results.density_example` and `Results.entropy_limits`. The sequence hypothesis `Entropy.FromBelow` must occur in the last of these only. No public result may require the auxiliary Cauchy property `Entropy.Regular`.

The source inventory and checksums are aids for locating changes. Meaningful comparisons of a TeX statement with its Lean counterpart still require reading the definitions and the quantifiers.

## Additional proof replay

From `lean/`, after the build, run

```sh
lake env python -B ../checks/nanoda.py
```

[nanoda.py](nanoda.py) streams the exported declarations and their dependencies from `leanexport` to `nanoda_bin` in the selected toolchain. It processes separate batches to stay within command length limits and checks the presence of every requested name. Nanoda rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Dependency closures of different batches can overlap. The stream is never stored as a proof file.

## Regenerating the tables after edits

The commands above leave the distributed reports unchanged. Even a change to the abstract affects the complete TeX digest in [Main.lean](../lean/Audit/Main.lean). If only the prose or line breaks change, refresh the line numbers and digest from the article directory.

```sh
python -B checks/verification_index.py --write
python -B checks/verification_index.py
```

Check that the statement hashes and linked declarations are unchanged. If a statement has changed, review the corresponding formal statement before accepting the new index.

To replace the arithmetic reports, use `--write` with `rows.py` and `phases.py`. To replace the proof reports, rebuild and run `audit.py --all --write` as above. The two short logs in [results/lean](../results/lean/) record individual runs. Read the new diagnostics before replacing those logs.
