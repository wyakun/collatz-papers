module

public import Collatz.Precision.Upper

/-!
# The local sum of absolute coefficients under a positive exchange bound
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s n h p F G : ℕ} {v γ C U A : ℝ}

theorem positive_mono (hs : 0 < s) (n : ℕ) (J : Finset ℕ)
    (h p : ℕ) (γ : ℝ) (ht : F ≤ G) :
    positive hs (Nat.le_add_right s n) J h p F δ γ ≤
    positive hs (Nat.le_add_right s n) J h p G δ γ := by
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => charge_nonneg _ _ _ _ _ _)
  intro i hi
  simp only [band,mem_erase,mem_Ioo] at *
  omega

def rawRate := rate (δ/(2*R₀))

theorem rawRate_pos : 0 < rawRate := by
  apply rate_pos
  · have := δ_pos
    have := R_pos
    positivity
  norm_num [δ,R₀]

theorem absolute_sum (hs : 0 < s) (hk : Fits v s h p) (hU : 0 ≤ U)
    (hC : SumBound hs n h p v rawRate (C * loss A s))
    (hb : ∀ i ∈ nonzero h p, Brief (s+n) s h p R₀ i →
      ‖coeff hs n h p i‖ ≤ U * loss A s) :
    localSum hs n h p ≤ D₀*(U+C)*loss A s := by
  obtain ⟨J,hJ,hc⟩ := hC
  have hl := (positive_mono hs n J h p rawRate hk.modulus.le).trans hc
  have hm := raw_sum (h := h) (p := p) hs (Nat.le_add_right s n) hJ δ_pos δ_lt
    R_pos R_enough (mul_nonneg hU (loss_pos A hs).le) hb
  rw [mul_assoc,add_mul]
  exact le_trans hm (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) D_pos.le)

end

end Collatz.Precision
