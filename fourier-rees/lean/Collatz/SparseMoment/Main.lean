module

public import Collatz.SparseMoment.Discount

/-!
# The exchange estimate and both Rees tests from the two external theorems
-/

@[expose] public section

namespace Collatz.SparseMoment

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open Opening (discount scale)
open NearbyTotals (bonus)

noncomputable section

/-- The only remaining inputs to the exchange estimate are the
two stated external Diophantine theorems. -/
theorem band (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) : Precision.Exchange :=
  RealDecay.band lines logs sparse

open Fourier GapLaw Precision Rees

/-- One common width works for the two push-forward tests. No
record estimate, moment hypothesis or upper bound on the mean is supplied. -/
theorem rees (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS)
    {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s →
        (∀ Y ⊆ range (N p), prob hs d (target s p Y) ≤ 4*Y.card/N p) ∧
        (∀ b, |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ)) :=
  RealDecay.rees lines logs sparse he hc

end

end Collatz.SparseMoment
