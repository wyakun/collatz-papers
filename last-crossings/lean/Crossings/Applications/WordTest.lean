module

public import Crossings.Finite.RunSpeed

/-! Exact small-word tests for the parity examples in §§1 and 6.
The sizes are integer caps for the reduced numerator and denominator. -/
@[expose] public section
namespace Crossings.Finite

theorem word_examples :
    checkWord ![0,1,1] 1 = false ∧ checkWord ![0,1,1] 2 = true ∧
    checkWord ![1,1,1] 1 = true := by
  decide +kernel

end Crossings.Finite
