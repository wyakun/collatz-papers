# Integer verification

[Hexagon v1](https://hexagonmath.org/2612.10504v1) · [Paper (PDF)](../paper/main.pdf) · [Article guide](../README.md) · [All six papers](../../README.md)

The main calculation in Section 6 of the [article](../paper/main.tex) uses two comparisons of natural numbers. The only free entries are the integers $v_{i,u}$. The Lean proofs derive the potential, the renewal inequality, the moment bound and the estimates at unbounded heights from these comparisons. This directory checks the two comparisons independently of Lean's evaluation machinery.

## Reproduction

Use Python 3.10 or later with the standard library, a C++17 compiler and a 64-bit little-endian machine. Keep assertions enabled in both Python and C++. OpenMP is optional. No network connection or data download is needed. Start in this directory. The commands use a new build directory so that no binary files enter the source tree.

In a Visual Studio x64 developer prompt run

```text
mkdir build
cd build
cl /nologo /std:c++17 /O2 /EHsc /openmp /DREPLAY ..\sharp_grid.cpp
cl /nologo /std:c++17 /O2 /EHsc ..\integer_check.cpp
python -B ..\reproduce.py .\sharp_grid.exe .\integer_check.exe --logs reports
```

With GCC and OpenMP the corresponding commands are

```sh
mkdir -p build
cd build
g++ -std=c++17 -O3 -fopenmp -DREPLAY ../sharp_grid.cpp -o sharp_grid
g++ -std=c++17 -O3 ../integer_check.cpp -o integer_check
python3 -B ../reproduce.py ./sharp_grid ./integer_check --logs reports
```

Omit the OpenMP option for a serial build. The generator uses at most six threads. A complete run performs two generations. Under load one generation can take more than 15 minutes. Allow about 4 GiB of available memory for the streamed run. The generator emits 1,632,586,752 bytes through a pipe. The two drivers do not save those bytes to disk. A run with no positional arguments checks both input constructions only. The option `--reports reports` compares two saved reports and regenerates the small input packets. It does not replay the large calculation.

The two full drivers can also be run separately from the build directory.

```sh
python3 -B ../sharp_rate.py ./sharp_grid
python3 -B ../integer_input.py ./sharp_grid ./integer_check
```

The [small finite tables](tables.py) require only `python -B tables.py` from this directory. The output compares exact forward enumeration with inverse maximization on all rows through depth nine. Products of rational numbers check the logarithmic identities. The rounded printed decimals play no role in any inequality.

## Input and witness

1. [sharp_rate.py](sharp_rate.py) uses exact fractions and binary search. It bounds the logarithms by a positive series with a geometric remainder. [integer_input.py](integer_input.py) constructs the same integers by integer Newton iteration and checks the two adjacent powers. Both `--data` outputs use ASCII decimal integers separated by spaces with one final LF.
2. The packet starts with `13 128 7`. At each index $0\le i\le1152$ it gives the rounded high-height candidate for exponent one followed by the ten upper multipliers $M_{i0},\ldots,M_{i9}$. At $i=0$ use $t_0$ at both ends. The final nine integers are the upper weights $T_k$. These data are deterministic.
3. [sharp_grid.cpp](sharp_grid.cpp) finds a table using the 198 sweeps of the article, with slack 35 and 65 initial accelerated sweeps. Row zero is a singleton at $1/4$ for this search. Successor cells are indexed from one. No test for a positive row reads row zero. The program also checks that extra row.
4. With `--stream`, the producer writes the 1152 positive rows in order. Within a row the unit residues modulo $3^{12}$ are in increasing order. The zero-based offset in 32-bit words of entry $(i,r)$ is
   \[
     (i-1)354294 + r-1-\lfloor r/3\rfloor .
   \]
   Every word consists of four bytes, least significant first. There is no length prefix, header or padding in the witness. The separate checker receives an ASCII header followed by those bytes.
5. The output of `integer_input.py --header` gives ten coefficients and then ten high-height candidates per positive row, nine tail weights and 128 integer upper limits in that order. All candidates for exponents two through ten are zero. The limits are the exact floors obtained by solving the upper comparison for the sum, evaluated with arbitrary precision.
6. [integer_check.cpp](integer_check.cpp) uses no code from the producer or the replay. It scans all admissible residue indices, computes the thirteen integer predecessor tables, checks the length and range of the witness, performs every local comparison, and reports the maximum of the correlated sum in each of the 128 high rows. It rejects a missing or extra byte. The driver tests the original large-integer inequality again on those maxima.

## Agreement and limits

The producer's final pass computes the residues using modular inverses. Its optional [replay](sharp_replay.h) constructs the lower bounds by forwarding predecessor classes at scale $2^{42}$, enumerates target classes first and follows the halving map from each initial class. These passes share the proposed vector and rounded weights. The standalone checker uses scale $2^{44}$, successive modular halvings and the open-left intersection tests. The two drivers share the generator. The validity of the witness depends on the integer checks and does not require convergence of the search.

| Quantity | Recorded result |
|---|---:|
| Search entries including row zero | 408,500,982 |
| Entries in the Lean input | 408,146,688 |
| Minimum and maximum | 35 and 122,803,888 |
| Terms inspected by the direct checker | 4,081,466,880 |
| Terms passing the height test | 1,535,665,094 |
| Smallest strict gap | 35,000,000,000 |
| Upper comparisons | 45,349,632 |
| Minimum integer headroom after division | 7,340,929,922,347 at row 1025 |
| Minimum scaled tail coefficient | 1819840929922347 / 1562500000000000 |
| Analytic margin before subtracting $1/500$ | 2675408669 / 676757812500 |

| Byte sequence | SHA-256 |
|---|---|
| Generator input | `12d8db3ac161126ba74ae78799447de980e3253179d30141b253c1e6d85cee4a` |
| Checker header | `32a68ec77dd33ae5137fe13ec41034a436446c1ffab371889b3ad60f67b3cb61` |
| Witness, omitting row zero | `5c4bc962251fd58bf76f1eef2c03c661c70df71b4583a161034267fe2f1bef59` |

For the original witness the 128 lines `CAP i z` in index order with LF endings have SHA-256 `26a76f865fab4a83f09cad35c54e6910ee83121501d79910e600a8f827f5e7ca`. The hashes identify the run. Checking a hash alone does not establish the theorem.

## A second witness in 22-bit fields

After the full run, start in the same build directory. On Windows use

```text
cl /nologo /std:c++17 /O2 /EHsc ..\compact.cpp
python -B ..\compact.py .\sharp_grid.exe .\compact.exe
python -B ..\reports_test.py reports
```

With GCC use

```sh
g++ -std=c++17 -O3 ../compact.cpp -o compact
python3 -B ../compact.py ./sharp_grid ./compact
python3 -B ../reports_test.py reports
```

This takes one additional generation. The [driver](compact.py) hashes the original pipe. The [checker](compact.cpp) packs it in memory, discards each original row and recomputes the two comparisons on the reduced table at the minimal exact scale $2^{29}$. A second build with `SCALE38` defined checks the same witness at $2^{38}$. Both runs gave the same bytes and minima. It then sends the packed bits to the driver, which checks their length, hash and the summary figures and verifies the high-row bounds. The same generator and header are used. The [negative tests](reports_test.py) make thirteen changes to saved reports in memory and check that each is rejected. They need no table generation. To save the output use `python -B -u ..\compact.py .\sharp_grid.exe .\compact.exe > compact.log` in the developer command prompt. Run `python -B ..\compact.py --check-log compact.log` to validate an existing report. With the additional options `--compact-log compact.log --orbit-log orbit.log` the negative tests make another 16 alterations to the two extra reports. Saved logs test the reporting logic. The full calculation requires freshly generated data.

For each unit in increasing order, take just the final segment of rows for which the strict height test at $k=0$ passes. Omitted entries are $35$. In increasing order of retained row index take the quotient $\lfloor v_{i,u}/35\rfloor$, least significant bit first. Concatenate these fields with no alignment between columns, fill bytes from the low end, and set the six unused high bits in the last byte to zero. Recover an entry by multiplying its field by $35$. Four-byte reads start at bit offsets $0,2,4,6$ within a byte, so they contain the whole field. Three extra zero bytes are allocated for safe access at the end. They are excluded from the stream.

| Quantity | Reduced witness |
|---|---:|
| Retained and omitted entries | 313,677,563 and 94,469,125 |
| Omitted entries different from 35 before packing | 145 |
| Least and greatest stored quotient | 79,943 and 3,508,682 |
| Least gap on retained entries | 1,479,539,907 |
| Cap comparisons | 45,349,632 |
| Least headroom after division | 7,366,897,116,550 at row 1025 |
| Least scaled tail coefficient | 36397337942331 / 31250000000000 |
| Payload | 862,613,299 bytes |
| SHA-256 | `ae9212d9a741078500d1274f4512b47a875359375e55748d818bcd63e468f439` |

[PairedCuts](../lean/Weights/PairedCuts.lean) proves that the strict tests give an initial segment of pairs. [Geometry](../lean/Weights/Geometry.lean) shows that only two adjacent entries can contribute to a child maximum and that no child interval crosses the high boundary. [Extremes](../lean/Weights/Extremes.lean) proves that exactly one entire column is omitted. [Short](../lean/Weights/Short.lean) justifies the default value and rounding under the stated slack and range conditions. [Packed](../lean/Weights/Packed.lean) proves the indexing bijection, the bit-field round trip and sufficiency of the shorter tests. [RoundTrip](../lean/Weights/RoundTrip.lean) proves that any fitting integer and any bounded byte sequence are recovered by re-encoding, and proves the formula for a 32-bit window at each 22-bit field. These theorems do not evaluate the number of retained sites or certify an actual file. The measured values above are external.

The 128 reduced `CAP` lines in index order with LF endings have SHA-256 `220176676749baadb9c70ee6919a209c8e611636af6cee472cd83e0797b39898`.

## A small test for residue dependence

[Proposition 6.1](../verification.md#r6-1) tests a proposed simplification of the one-bit argument. No potential satisfying that inequality can take the same value on every admissible residue at each height. The proof uses four residues and a piecewise linear test function. It is independent of the grid comparison. Run `python -B independent/scalar.py` from this directory to check the table and selected constants directly from the paper, including ten negative tests.

## Other implementations

The [independent arithmetic checks](independent/README.md) include a traversal in powers-of-two order, different parameter and predecessor constructions and an exact division of the cap inequality. Its full run shares the generator. All 128 maxima for the original witness agree. There were 1,365,432 exact cutoff equalities. A separate implementation recovers the nine-row example directly from 67,108,864 odd starts, with rigorous intervals for the printed logarithms. The separate [packed reader](independent/README.md#checking-the-actual-packed-stream) verifies the actual 22-bit fields before recomputing all gap and cap comparisons. The [saved reports](../results/README.md) come from MSVC on Windows and GCC in Ubuntu 22.04 under WSL. From this directory, `python -B results.py` checks their arithmetic summaries, compares all 128 maxima for each representation and runs the negative tests. For a fresh witness, use the commands above.

## Arithmetic and Lean correspondence

- [Arithmetic](../lean/Weights/Arithmetic.lean) specifies the bounded table and its two natural-number tests. `pre` uses the full maximum over exponents through $j+3$ in the transition from depth $j$. Rounding is characterized by `ceilRoot_iff`.
- [Clock](../lean/Weights/Clock.lean) and [Exact](../lean/Weights/Exact.lean) give exact rounding whenever $9n\le4(m+1)$ for scale $2^m$. [AllDepths](../lean/Weights/AllDepths.lean) shows necessity, via a longest record at every depth. The [single endpoint test](../lean/Weights/ClockExample.lean) independently establishes the lower bound $m\ge29$ at depth thirteen by kernel reduction. The [small integer test](../lean/Weights/Basin.lean) in Section 10 is also checked by the kernel. These proofs are independent of the large table.
- [Packet](../lean/Weights/Packet.lean) supplies a natural-number test for each constant in the header of the direct checker. After `lake build`, run `python -B packet.py --show` here. The script packs the header into groups of at most 100 entries in base $2^{64}$, checks the round trip and sends 232 explicit block theorems to Lean. The kernel checks every one of the 11,520 multipliers, 11,520 upper candidates, nine tail weights and 128 integer limits using `decide +kernel`. The proof of `rounded_iff` compares adjacent 84th powers for the multipliers. There is no reliance on compiled reduction. To retain the generated Lean statements use `python -B packet.py --emit PacketBlocks.lean`, then run Lean on the file in the project environment. Check the printed header hash against the direct run. The header is a list of parameters, independent of the proposed witness.
- [Bytes](../lean/Weights/Bytes.lean) proves the indexing identities for unit residues, the exact little-endian encoding and the table round trip. [Wire](../lean/Weights/Wire.lean) proves `direct_equivalence`. A fixed-length byte sequence passing the mathematical version of the direct tests exists if and only if `Grid.Certificate` holds. `keep_iff` cancels $512\cdot 2^a$ from the cutoff comparison. `allowable_iff` justifies the precomputed upper limit in the header.
- [Bounds](../lean/Weights/Bounds.lean) proves $2^j(D+b_j)\le3^jD$ and $b_j<300D$ through depth 13. For both packets the sum of the relevant multipliers is less than $2\cdot10^9$. In a checked table $v<3\cdot10^8$, so the two weighted sums are below $6\cdot10^{17}<2^{63}$. The comparison involving the predecessor bound uses $b_{13}<w_i(D/d_a)$, which fits without multiplying $b_{13}$ by $d_a$.
- In the proposal the row indices are below $2^{31}$, the entry guard is $v<12\cdot10^8$ at every sweep, and the weighted total before division is bounded by $24\cdot10^{17}+36\cdot10^9<2^{63}$. The signed difference for the acceleration has absolute value below $12\cdot10^8$, and adding a quarter of it gives at most $15\cdot10^8$. The primary and replay checks recompute the comparisons from the resulting table.
- [GridSplit](../lean/Weights/GridSplit.lean) proves the Euclidean split of the cap inequality, bounds the products in that split and in the direct 29-bit comparison, and recovers the original strict test. [GridReader](../lean/Weights/GridReader.lean) treats a packed stream as a little-endian integer. It proves the sequential read rule, the padding test and the equivalence of the decoded comparisons to the short test. The arithmetic of the layout is proved for any field count. Enumeration gives the particular count used here.
- [Checks](../lean/Weights/Checks.lean) derives the intermediate real-analysis interface from the natural-number tests. [High](../lean/Weights/High.lean) proves the bound for the entire unbounded range by halving. [Drift](../lean/Weights/Drift.lean) proves the one-bit inequality.

Lean does not verify the C++ or Python implementations, their compilation, the operating system or the complete enumeration of the witness. The byte-stream equivalence is a theorem about the specified arithmetic. The proof of the article still takes the existence of the checked table as an explicit premise.
