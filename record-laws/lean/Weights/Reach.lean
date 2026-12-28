module

public import Weights.Exits

/-! A ballot estimate for reaching an upper height before a lower boundary and a deadline. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2
namespace Crossing

variable {t a b : ℝ} {n : ℕ}

def reach (a b : ℝ) (w : Bits n) := ∃ j ≤ n, b ≤ a + level w j ∧
  ∀ i ≤ j, 0 ≤ a + level w i

lemma later (ha : a < b) (x : Bool) (w : Bits n) (hw : reach a b (Powers.startBit x w)) :
    reach (a+((x.toNat:ℝ)-Rates.slope)) b w := by
  obtain ⟨_|j,hj,hb,h⟩ := hw
  · simp [level] at hb
    linarith
  refine ⟨j,by omega,?_,?_⟩
  · simpa only [level,height_step x w (by omega : j ≤ n),one_mul,add_assoc] using hb
  intro i hi
  have he := h (i+1) (by omega)
  simpa only [level,height_step x w (by omega : i ≤ n),one_mul,add_assoc] using he

lemma reach_cost (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 1 ≤ t*b) (n : ℕ) (ha : -1 ≤ a) :
    exp (t*b)*prob Rates.slope (reach a b (n := n)) ≤
      2*exp (t^2*n)*ramp t a := by
  induction n generalizing a
  all_goals
    by_cases h : b ≤ a
    · have hr := ramp_nn ht ha
      apply le_trans (mul_le_of_le_one_right (exp_pos _).le (prob_le_one slope_bias _))
      apply (finish ht hb h).trans
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (one_le_exp (by positivity))) hr
    have hn := lt_of_not_ge h
    by_cases hz : a < 0
    · have he {N : ℕ} (w : Bits N) (hw : reach a b w) : False := by
        obtain ⟨j,_,_,hh⟩ := hw
        have hu' := hh 0 (Nat.zero_le _)
        simp [level] at hu'
        linarith
      rw [prob_empty _ he,mul_zero]
      exact mul_nonneg (by positivity) (ramp_nn ht ha)
  · have he (w : Bits 0) (hw : reach a b w) : False := by
      obtain ⟨j,hj,hb',_⟩ := hw
      simp [level,Nat.eq_zero_of_le_zero hj] at hb'
      linarith
    rw [prob_empty _ he,mul_zero]
    exact mul_nonneg (by positivity) (ramp_nn ht ha)
  rename_i n ih
  have hp := slope_bias.1
  have hc := slope_bias.compl.1
  have hi (x : Bool) : exp (t*b) * prob Rates.slope
      (fun w : Bits n => reach a b (Powers.startBit x w)) ≤
      2 * exp (t^2*n) * ramp t (a+(x.toNat-Rates.slope)) :=
    (mul_le_mul_of_nonneg_left (prob_mono slope_bias (later hn x)) (exp_pos _).le).trans
      (ih (by linarith [Nat.cast_nonneg (α := ℝ) x.toNat]))
  have hh := add_le_add (mul_le_mul_of_nonneg_left (hi true) hp.le)
    (mul_le_mul_of_nonneg_left (hi false) hc.le)
  simp only [Bool.toNat_true,Nat.cast_one,Bool.toNat_false,Nat.cast_zero] at hh
  rw [prob_step,Nat.cast_succ,mul_add (t^2),mul_one,exp_add]
  linarith only [hh,mul_le_mul_of_nonneg_left (step ht hu (le_of_not_gt hz)) (exp_pos (t^2*n)).le]

lemma reach_prob (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 1 ≤ t*b) (ha : 0 ≤ a)
    (ht' : t*(a+1) ≤ 1) (n : ℕ) :
    prob Rates.slope (reach a b (n := n)) ≤ 8*(a+1)*t*exp (t^2*n - t*b) := by
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  apply (reach_cost ht hu hb n (by linarith : -1 ≤ a)).trans
  exact (mul_le_mul_of_nonneg_left (start ht ha ht') (by positivity : 0 ≤ 2*exp (t^2*n))).trans_eq
    (by ring)

end Crossing

end
end Collatz.Weights
