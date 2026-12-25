module

public import Collatz.Exchange.Band
public import Collatz.Precision.Rees

/-!
# A common width for both push-forward estimates
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Fourier GapLaw Precision Rees

/-- The two questions use different tests on the same law. One width
works for both, uniformly for every positive length and every permitted
mean. The local input estimates are separate from the external theorem. -/
theorem rees (ext : Subspace.External.Schlickewei23)
    (dense : Compact) (sparse : Sparse) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s →
        (∀ Y ⊆ range (N p), prob hs d (target s p Y) ≤ 4*Y.card/N p) ∧
        (∀ b, |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ)) := by
  have hx := exchange ext dense sparse
  obtain ⟨v,hv,h₁⟩ := rees_one he hx
  obtain ⟨w,hw,h₂⟩ := rees_four_one he hc hx
  refine ⟨min v w,lt_min hv hw,?_⟩
  intro s hs d hd p hp
  have hv' := hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hw' := hp.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  exact ⟨fun Y hY => (h₁ s hs d hd p hv' Y hY).1, h₂ s hs d hd p hw'⟩

end

end Collatz.Exchange
