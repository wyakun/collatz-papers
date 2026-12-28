module

public import Weights.Bounds
public import Weights.Dichotomy
public import Weights.Elementary
public import Weights.Packet
public import Weights.Extremes
public import Weights.RoundTrip
public import Weights.SlowDimension
public import Weights.OptimalCut
public import Weights.GridBoundary
public import Weights.GridReader
public import Weights.Components
public import Weights.Scalar

/-!
# Critical weights and the 2-adic dimension of Collatz records

The main namespace is `Collatz.Weights`. For the finite arithmetic input see
`Grid.Certificate` and `Grid.Checked` in Weights.Arithmetic. Start with
`all_moments`, `joint_laws`, `label_count`,
`tree_dimension`, `small_gauge` and `total_decrease`. The survival results
`negative_survival`, `center_lower`, `center_upper` and `positive_survival`,
as well as `near_transition`, `dimension_elementary`, `level_law`, `gain_law`,
`maximal_singleton`, `Clock.sharp_duration`, `Slow.minimal_level`, `Slow.scale_iff`, `Clock.slowest_dimension`,
`Scalar.residue_needed`, `finiteGain_size`, `escape_test`, `other_cycle_test`, `rising_dimension`, `upperGain_dimension` and `rising_small`, are independent of all external inputs.
-/
