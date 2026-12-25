module

public import Collatz.Fourier.Average

/-!
# Cancellation by a successful pair and the positive rate
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

def rate (δ : ℝ) := -Real.log (Real.cos (π*δ))

variable {δ x : ℝ}

lemma small_angle (hd : 0 < δ) (hu : δ < 1/2) :
    0 < π*δ ∧ π*δ < π/2 := by
  exact ⟨mul_pos Real.pi_pos hd,
    by simpa only [mul_one_div] using mul_lt_mul_of_pos_left hu Real.pi_pos⟩

lemma cos_pos (hd : 0 < δ) (hu : δ < 1/2) : 0 < Real.cos (π*δ) := by
  have h := small_angle hd hu
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,h.2],h.2⟩

lemma rate_pos (hd : 0 < δ) (hu : δ < 1/2) : 0 < rate δ := by
  have h := small_angle hd hu
  unfold rate
  apply neg_pos.mpr
  apply Real.log_neg (cos_pos hd hu)
  have hl := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (show π*δ ≤ π by linarith [h.1,h.2]) h.1
  rwa [Real.cos_zero] at hl

lemma half_away (hd : 0 < δ) (hx : δ ≤ |x - round x|) :
    ‖half x‖ ≤ Real.cos (π*δ) := by
  let t := x - (round x:ℝ)
  have h : half x = half t := by
    rw [← half_period t (round x),show t + round x = x from sub_add_cancel _ _]
  have ha : 0 ≤ π*|t| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have hb : π*|t| ≤ π/2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
  have hp : 0 ≤ Real.cos (π*|t|) := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hb
  rw [h,half_norm,← Real.cos_abs,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg hp]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_pos Real.pi_pos hd).le
    (by linarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hx Real.pi_pos.le)

open Classical in
def hits {J : Type*} (S : Finset J) (ok : J → Prop) := (S.filter ok).card

lemma product_bound {J : Type*} (S : Finset J) (ok : J → Prop) (f : J → ℝ)
    (hd : 0 < δ) (hu : δ < 1/2)
    (hs : ∀ j ∈ S, ok j → ∀ k : ℤ, δ < |f j - k|) :
    ‖∏ j ∈ S, half (f j)‖ ≤ Real.exp (-rate δ * hits S ok) := by
  classical
  rw [rate,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (cos_pos hd hu),hits,
    ← prod_const,prod_filter,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j hj
  by_cases h : ok j
  · rw [ite_eq_left h]
    exact half_away hd (hs j hj h _).le
  rw [ite_eq_right h]
  exact half_le _

end

end Collatz.Fourier
