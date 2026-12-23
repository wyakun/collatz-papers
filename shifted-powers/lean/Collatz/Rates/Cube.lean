module

public import Collatz.Rates.Main
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Collatz.Rates

open Real Finset

noncomputable section


theorem slope_decimal : 0.630929753 < slope ∧ slope < 0.630929755 := by
  have hp : 0 < log 3 := by linarith [log_three_gt_d9]
  rw [slope,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · linarith [log_two_gt_d9,log_three_lt_d9]
  · linarith [log_two_lt_d9,log_three_gt_d9]

theorem cube_bias : 0.629960524 < qd 3 ∧ qd 3 < 0.629960526 := by
  have he := qd_equation (show 0 < 3 by decide)
  have hp := qd_half (show 0 < 3 by decide)
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ (show 0 ≤ 2 * qd 3 by linarith)
      (show 2 * qd 3 ≤ 2 * 0.629960524 by linarith) 3
    rw [he] at hh
    norm_num at hh
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2 * 0.629960526)
    (show 2 * 0.629960526 ≤ 2 * qd 3 by linarith) 3
  rw [he] at hh
  norm_num at hh

theorem numerical_transition :
    qd 3 < 63/100 ∧ 63/100 < slope ∧ slope < 2/3 ∧ 2/3 < qd 2 := by
  have h := qd_equation (show 0 < 2 by decide)
  refine ⟨by linarith [cube_bias.2],slope_bounds.1,slope_bounds.2,?_⟩
  nlinarith [qd_half (show 0 < 2 by decide)]

private lemma scaled_log {x : ℝ} (hx : |x| ≤ 0.003) :
    |(1+x)*log (1+x)-x-(x^2/2-x^3/6)| ≤ 0.0000000002 := by
  have hs : |(-x)| < 1 := by rw [abs_neg]; linarith
  have h := abs_log_sub_add_sum_range_le hs 3
  rw [abs_neg,show 3+1 = 4 by rfl] at h
  have hq : |x|^4 ≤ (0.003:ℝ)^4 := pow_le_pow_left₀ (abs_nonneg _) hx _
  have hu : |x|^4 / (1-|x|) ≤ 0.00000000009 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hp := h.trans hu
  norm_num [sum_range_succ] at hp
  have hm := mul_le_mul (show |1+x| ≤ 1.003 by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hx]) hp (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  rw [abs_le] at hm ⊢
  have h4 : x^4 ≤ 0.003^4 := by simpa only [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^4)] using hq
  constructor <;> linarith [show 0 ≤ x^4 by positivity]

private lemma gap_part {a b : ℝ} (hb : 0 < b) (x : ℝ) (hx : x = (a-b)/b) :
    a * log (a/b) - (a-b) = b * ((1+x)*log (1+x)-x) := by
  rw [show 1+x = a/b by rw [hx]; field_simp; ring,hx]
  field_simp

private lemma gap_first :
    0.629960524 * 0.0000011827 ≤ slope * log (slope / qd 3) - (slope-qd 3) ∧
    slope * log (slope / qd 3) - (slope-qd 3) ≤ 0.629960526 * 0.0000011832 := by
  obtain ⟨al,au⟩ := slope_decimal
  obtain ⟨bl,bu⟩ := cube_bias
  let x := (slope-qd 3)/qd 3
  have hb : 0 < qd 3 := by linarith
  have l : 0.00153854 ≤ x := (le_div_iff₀ hb).mpr (by linarith)
  have u : x ≤ 0.00153857 := (div_le_iff₀ hb).mpr (by linarith)
  have h := abs_le.mp (scaled_log (x := x) (by rw [abs_le]; constructor <;> linarith))
  have hp : 0 ≤ x := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num) l 2
  have h3 := pow_le_pow_left₀ (by norm_num) l 3
  have H2 := pow_le_pow_left₀ hp u 2
  have H3 := pow_le_pow_left₀ hp u 3
  rw [gap_part (a := slope) hb x rfl]
  exact ⟨mul_le_mul bl.le (by linarith only [h,h2,H3]) (by norm_num) hb.le,
    mul_le_mul_of_nonneg_left (by linarith only [h,H2,h3]) hb.le |>.trans
      (mul_le_mul_of_nonneg_right bu.le (by norm_num))⟩

private lemma gap_second :
    0.370039474 * 0.0000034330 ≤
        (1-slope) * log ((1-slope) / (1-qd 3)) - ((1-slope)-(1-qd 3)) ∧
    (1-slope) * log ((1-slope) / (1-qd 3)) - ((1-slope)-(1-qd 3)) ≤
        0.370039476 * 0.0000034336 := by
  obtain ⟨al,au⟩ := slope_decimal
  obtain ⟨bl,bu⟩ := cube_bias
  let x := (slope-qd 3)/(1-qd 3)
  have hb : 0 < 1-qd 3 := by linarith
  have l : 0.00261924 ≤ x := (le_div_iff₀ hb).mpr (by linarith)
  have u : x ≤ 0.00261928 := (div_le_iff₀ hb).mpr (by linarith)
  have h := abs_le.mp (scaled_log (x := -x) (by rw [abs_le]; constructor <;> linarith))
  have hp : 0 ≤ x := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num) l 2
  have h3 := pow_le_pow_left₀ (by norm_num) l 3
  have H2 := pow_le_pow_left₀ hp u 2
  have H3 := pow_le_pow_left₀ hp u 3
  rw [gap_part (a := 1-slope) hb (-x) (by unfold x; ring)]
  exact ⟨mul_le_mul (by linarith) (by linarith only [h,h2,h3]) (by norm_num) hb.le,
    mul_le_mul_of_nonneg_left (by linarith only [h,H2,H3]) hb.le |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))⟩

/-- A rigorous enclosure for the rounded value quoted in the introduction. -/
theorem cube_gap :
    0.000002015 < rate 2 - rate 3 ∧ rate 2 - rate 3 < 0.000002016 := by
  rw [entropy_gap (show 3 ≤ 3 by decide)]
  constructor <;> linarith [gap_first,gap_second]

end

end Collatz.Rates
