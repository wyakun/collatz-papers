module

public import Collatz.Exchange.Local

/-!
# Tails after summing over a linear band of frequencies
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Fourier GapLaw

def width (r : ℕ) := min (σ r/8) (lossRate r/2)

lemma width_pos (r : ℕ) : 0 < width r :=
  lt_min (div_pos (σ_pos _) (by norm_num)) (div_pos (lossRate_pos _) two_pos)

lemma width_le (r : ℕ) : width r ≤ σ r/8 := min_le_left _ _

lemma card_upper (F : ℕ) : (band F).card ≤ 2*F := by
  unfold band
  apply le_trans card_erase_le
  rw [Int.card_Ioo]
  omega

lemma count_bound {v : ℝ} (hv : 0 ≤ v) (s : ℕ) :
    ((band (cutoff v s)).card:ℝ) ≤ 4*radius v s := by
  have h : (cutoff v s:ℝ) ≤ 2*radius v s := by
    rw [cutoff,Nat.cast_succ]
    linarith [Nat.floor_le (radius_pos v s).le,radius_large hv s]
  have hb := Nat.cast_le (α := ℝ) |>.mpr (card_upper (cutoff v s))
  push_cast at hb
  linarith

theorem decay (r : ℕ) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, radius (width r) s * exp (-lossRate r*s) ≤ GapLaw.loss A s := by
  let a := (2:ℝ)^(width r) * exp (-lossRate r)
  have ht : a < 1 := by
    unfold a
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),← exp_add,exp_lt_one_iff]
    have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hu : width r ≤ lossRate r/2 := min_le_right _ _
    linarith [lossRate_pos r,mul_le_of_le_one_left (width_pos r).le hl]
  filter_upwards [GapLaw.exp_le (by unfold a; positivity) ht A] with s hs
  rw [radius,mul_comm (-lossRate r),exp_nat_mul,← mul_pow]
  exact hs

theorem rare (r : ℕ) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop,
      ((band (cutoff (width r) s)).card:ℝ)*discarded r s ≤ 16*r*GapLaw.loss A s := by
  filter_upwards [decay r A] with s hs
  unfold discarded
  apply (mul_le_mul_of_nonneg_right (count_bound (width_pos r).le s) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) r)]

end

end Collatz.Exchange
