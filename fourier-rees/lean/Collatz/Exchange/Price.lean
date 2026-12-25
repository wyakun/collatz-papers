module

public import Collatz.Exchange.Frequencies

/-!
# Paying once for the entering state and once for the prescribed total
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Fourier GapLaw

lemma recover (A : ℝ) {s : ℕ} (hs : 0 < s) :
    (s:ℝ)^2 * loss (A+2) s = loss A s := by
  have hs' : (0:ℝ) < s := by positivity
  rw [GapLaw.loss,GapLaw.loss,rpow_add hs', rpow_two]
  field_simp

theorem price_bound (r : ℕ) (A : ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ s : ℕ in atTop,
      price s r (band (cutoff (width r) s)) (L * loss (A+2) s) ≤
        4*(2*L+16*r) * loss A s := by
  filter_upwards [rare r (A+2),eventually_gt_atTop 0] with s h hs
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hl := (loss_pos (A+2) hs).le
  unfold price
  rw [← recover A hs]
  have h₁ := mul_le_mul_of_nonneg_right (show (s:ℝ)+1 ≤ 2*s by linarith)
    (mul_nonneg hL.le hl)
  have h₂ := h.trans (le_mul_of_one_le_left (by positivity) hs')
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : (0:ℝ) ≤ 4*s)).trans
  exact le_of_eq (by ring)

end

end Collatz.Exchange
