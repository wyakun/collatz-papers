module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# External lower bound for linear forms in the logarithms of 2 and 3

All uses pass this statement as a parameter. The proof needs only h = 0.
-/

@[expose] public section

namespace Collatz.Separation.External

open Real

noncomputable section

def size (a b : ℤ) := max a.natAbs b.natAbs

/-- Unverified external input. I. V. Bondareva, M. Yu. Luchin and
V. Kh. Salikhov, Chebyshevskii Sbornik 19 (2018), Theorem 1, page 18.
https://doi.org/10.22405/2226-8383-2018-19-1-15-25
No numerical threshold is assumed. -/
def BLS : Prop :=
  ∃ H₀ : ℕ, ∀ a b h : ℤ, H₀ < size a b →
    (size a b : ℝ)^(-(4.116201:ℝ)) < |a*log 2 + b*log 3 + h|

end

end Collatz.Separation.External
