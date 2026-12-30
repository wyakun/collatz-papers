module

public import CollatzRank.OrderBound

/-! A choice of the cutoff giving a subexponential bound with an explicit constant. -/

@[expose] public section
namespace CollatzRank
open Real
noncomputable section

def cutoff (m : ℕ) : ℕ := ⌊√((m:ℝ)*log (2*m))/2⌋₊

/-- The estimate covers the extra factor m needed for a weighted table. -/
theorem log_deadline {m : ℕ} (hm : 0 < m) :
    log ((m:ℝ)*orderBound m (cutoff m)) ≤ 11*√((m:ℝ)*log (2*m)) := by
  let S := √((m:ℝ)*log (2*m))
  let t := cutoff m
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (0:ℝ) < m := by positivity
  have hl : 0 < log (2*(m:ℝ)) := log_pos (by linarith)
  have hs : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have he : S^2 = (m:ℝ)*log (2*m) := Real.sq_sqrt (by positivity)
  have ht : 2*(t:ℝ) ≤ S := by
    have h : (t:ℝ) ≤ S/2 := Nat.floor_le (by positivity)
    linarith
  have ht' : S ≤ 2*((t:ℝ)+1) := by
    have h : S/2 < (t:ℝ)+1 := Nat.lt_floor_add_one (S/2)
    linarith
  have hfour : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ha : (log 4+4)*(2*t) ≤ 6*S := by
    exact (mul_le_mul_of_nonneg_right (by linarith : log 4 + 4 ≤ 6)
      (by positivity : 0 ≤ 2*(t:ℝ))).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hb : (m:ℝ)/(t+1) * log (2*(m:ℝ)^2) ≤ 4*S := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hlog : log (2*(m:ℝ)^2) ≤ 2*log (2*(m:ℝ)) := by
      have eq : log ((2*(m:ℝ))^2) = 2*log (2*(m:ℝ)) := by rw [Real.log_pow]; norm_num
      rw [← eq]
      exact Real.log_le_log (by positivity) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hlog h₂.le,mul_le_mul_of_nonneg_left ht' hs.le]
  have hc : log m ≤ S := by
    have hlm := Real.log_le_log h₂ (show (m:ℝ) ≤ 2*m by linarith)
    have hu : (log m)^2 ≤ (m:ℝ)*log (2*m) := by
      rw [sq]
      exact mul_le_mul (by linarith [log_le_sub_one_of_pos h₂]) hlm
        (log_nonneg h₁) h₂.le
    nlinarith
  have hp : 0 < orderBound m t :=
    Nat.mul_pos (Nat.lcmUpto_pos _) (by positivity)
  change log ((m:ℝ)*orderBound m t) ≤ 11*S
  rw [log_mul (by positivity) (by positivity)]
  linarith [log_orderBound hm t]

end
end CollatzRank
