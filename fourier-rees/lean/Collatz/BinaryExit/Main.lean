module

public import Collatz.BinaryExit.RealCut

/-!
# The push-forward estimates after resolving binary exits
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

theorem band (ext : Collatz.Subspace.External.Schlickewei23)
    (hc₀ : RealCut) (hs : Sparse) : Precision.Exchange :=
  Exchange.exchange ext (Watch.compact (observation hc₀)) hs

open Fourier GapLaw Precision Rees

/-- Intermediate reduction. The real exit and sparse estimates are
discharged in the proof of Collatz.SparseMoment.rees. -/
theorem rees (ext : Collatz.Subspace.External.Schlickewei23)
    (hc₀ : RealCut) (hsparse : Sparse) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s →
        (∀ Y ⊆ range (N p), prob hs d (target s p Y) ≤ 4*Y.card/N p) ∧
        (∀ b, |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ)) :=
  Exchange.rees ext (Watch.compact (observation hc₀)) hsparse he hc

end

end Collatz.BinaryExit
