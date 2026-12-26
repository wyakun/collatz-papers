module

public import Records.GrowthBound

/-! The logarithmic boundary, reserve and shortening thresholds, before fixing the upper barrier. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale
variable {κ : ℝ}

def box (n : ℕ) (B T : ℝ) :=
  ⌈(3*n:ℝ)*exp B*(1+n)^2*exp T + 1⌉₊

lemma box_poly {B T : ℕ → ℝ} (hb : Slow B) (ht : Slow T) :
    Poly (fun n => box n (B n) (T n)) :=
  (((((poly_const (by norm_num : (0:ℝ) ≤ 3)).mul poly_id).mul hb.exponential).mul
    (((poly_const zero_le_one).add poly_id).pow 2)).mul ht.exponential).add
      (poly_const zero_le_one) |>.ceil

lemma span_box {n S : ℕ} {B T : ℝ} (hs : (S:ℝ) ≤ 3*n) :
    spanCost n S B (exp (-T)) ≤ box n B T := by
  apply le_trans _ (Nat.le_ceil _)
  rw [spanCost,peakBudget,exp_neg,div_inv_eq_mul]
  have hu : S*exp B/3 ≤ 3*n*exp B := by
    linarith only [mul_le_mul_of_nonneg_right hs (exp_pos B).le,
      show (0:ℝ) ≤ n*exp B by positivity]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity)) (exp_pos _).le) (by norm_num)

lemma initial (hk : 0 < κ) :
    ∃ (B T : ℕ → ℝ) (k L : ℕ → ℕ), Slow B ∧ Slow T ∧ Slow (fun n => k n) ∧
      Slow (fun n => L n) ∧ ∀ᶠ n : ℕ in atTop,
      0 ≤ B n ∧ 0 ≤ T n ∧ exp (-κ*B n) ≤ unit n ∧ slope^k n ≤ unit n ∧
      4*exp (-T n) < 1/3^k n ∧ 0 < L n ∧ ∀ S : ℕ, (S:ℝ) ≤ 3*n →
      largePrice S n (box n (B n) (T n)) (L n) ≤ unit n := by
  have h := poly_const zero_le_one
  obtain ⟨b,hb,h₁⟩ := h.beat hk
  obtain ⟨k,hk',h₂⟩ := h.cut slope_bias.1 slope_bias.2
  have h₃ := (poly_const (by norm_num : (0:ℝ) ≤ 4)).mul (hk'.power (by norm_num : (1:ℝ)<3))
  obtain ⟨t,ht,h₃⟩ := h₃.raise
  have hB := slow_x.scale hb
  have hT := slow_x.scale ht
  have hb' := box_poly hB hT
  have o := poly_const zero_le_one
  have y := ((poly_const (by norm_num : (0:ℝ) ≤ 3)).mul poly_id).add o
  have z := ((poly_const (by norm_num : (0:ℝ) ≤ 2)).mul hb').add o
  obtain ⟨L,hL,h₄⟩ := (y.mul (y.mul ((poly_id.add o).mul z))).cut decay_bounds.1 decay_bounds.2
  refine ⟨_,_,k,L,hB,hT,hk',hL,?_⟩
  filter_upwards [x_large 1,h₁,h₂,h₃,h₄] with n hx h₁ h₂ h₃ h₄
  have hx' := zero_lt_one.trans_le hx
  refine ⟨by positivity,by positivity,by simpa using h₁,by simpa using h₂.2,?_,h₄.1,?_⟩
  · rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h₃
  intro S hs
  have hd := decay_bounds.1
  apply le_trans _ h₄.2
  unfold largePrice
  simp only [mul_assoc]
  gcongr
end Scale

end
end Collatz.B2
