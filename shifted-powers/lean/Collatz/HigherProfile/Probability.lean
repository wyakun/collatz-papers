module

public import Collatz.HigherProfile.Profiles

/-!
# Conditioning on the two actual events
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d t : ℕ}

def law (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  raw d c t z / probability d t (event c)

lemma law_sum (d : ℕ) (c : Condition) (t : ℕ) : Summable (law d c t) :=
  (raw_sum d c t).div_const _

theorem actual_norm (d : ℕ) (c : Condition) (ht : 0 < t) :
    normalized (actual d c t) = law d c t := by
  funext z
  rw [normalized,actual_total _ _ ht,actual,mul_div_mul_left _ _ (rescale_pos d t).ne',law]

lemma law_mass (hd : 3 ≤ d) (ht : 0 < t) (c : Condition) : total (law d c t) = 1 := by
  rw [← actual_norm d c ht]
  exact norm_total (actual_pos hd ht c)

lemma law_nn (ht : 0 < t) (d : ℕ) (c : Condition) (z : ℕ × ℕ) : 0 ≤ law d c t z := by
  rw [← actual_norm d c ht]
  exact norm_nonneg (actual_nn d c t) _

lemma norm_product (hd : 3 ≤ d) (c : Condition)
    (ht : Summable (massGrid (qd d) d t)) :
    normalized (model d c t) =
      tensor (normalized (massGrid (qd d) d t)) (normalized (right d c t)) := by
  funext z
  rw [normalized,model_total hd c ht,model,tensor,tensor,normalized,normalized,
    mul_assoc (coeff d),mul_div_mul_left _ _ (coeff_pos hd).ne',div_mul_div_comm]

theorem conditional (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (law d c t)
      (tensor (normalized (massGrid (qd d) d t)) (normalized (right d c t))))
      atTop (𝓝 0) := by
  let a : ℝ := coeff d*(1/2)*lower d
  have ha : 0 < a := mul_pos (mul_pos (coeff_pos hd) (by norm_num)) (lower_pos hd)
  have ht := (joint hd c).const_mul (2/a)
  rw [mul_zero] at ht
  apply small_of_abs ht
  filter_upwards [grid_active hd,model_floor hd c,eventually_gt_atTop 0] with t hf hm hp
  rw [abs_of_nonneg (gap_nonneg _ _),← norm_product hd c hf,← actual_norm d c hp]
  exact normalization_gap (actual_sum _ _ _) (model_sum hd c hf) (actual_nn d c t)
    (actual_pos hd hp c) ha hm

end

end Collatz.HigherProfile
