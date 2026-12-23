module

public import Collatz.Polynomial.Empty
public import Collatz.Polynomial.Ratios

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

/-- All alternatives of the polynomial first-descent theorem.
    The function b is only constrained at admissible critical images
    and only in the first alternative. -/
theorem polynomial (p : ℤ[X]) (hp : Starts p) :
    let f := lift2 p
    ((regularSet f).Nonempty → ∀ b : R → ℝ, Frequencies f b →
      Tendsto (fun t : ℕ => -log (actual p safe t) / t) atTop (𝓝 (opt f b)) ∧
      (opt f b < rate 2 ↔ ∃ a ∈ active f, kappa f a < threshold (b a)) ∧
      ((∀ a ∈ active f, threshold (b a) < kappa f a) →
        ∃ C > 0, Tendsto (fun t => actual p safe t / survival 2 t) atTop (𝓝 C))) ∧
    (¬(regularSet f).Nonempty → (active f).Nonempty →
      SameOrder (actual p safe) (fun t => exp (-(t:ℝ)*sInf (kappa f '' active f)))) ∧
    (¬(regularSet f).Nonempty → ¬(active f).Nonempty → ∀ᶠ t in atTop, actual p safe t = 0) := by
  refine ⟨?_,no_regular hp,eventually_zero hp⟩
  intro hr b hb
  exact ⟨poly_rate hp hr hb,strict_improvement hp.nonconstant hb,strict_ratio hp hr hb⟩

end

end Collatz.Local
