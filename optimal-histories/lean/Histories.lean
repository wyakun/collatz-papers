module

public import Histories.Columns
public import Histories.Edges
public import Histories.FixedPhase
public import Histories.Misplaced
public import Histories.Registers
public import Histories.Support
public import Histories.Totals
public import Histories.TurnCode
public import Histories.Weights
public import Histories.WordValues

/-!
# Optimal Inverse Histories and Component Energies for the Collatz Map

All results live in `Collatz.Histories`. Start with `component_recovery`,
`phase_minima`, `integer_rises` and `rational_drops`. The executable
version of the observed array is `fromColumns`. Its ratio is exact
by `two_columns` and `readBlock_exact`. See `finite_column_recovery`.
Use `support_stable` for eventual membership at each coordinate,
`tail_max` for the escaping case, and `checkTurn_stops` and
`turnStarts_exact` for finite recovery on a given cycle.
The costed row implementation is verified by `counted_solver`. The file
`verification.md` lists the individual statements and conventions.
-/
