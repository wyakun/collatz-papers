module

public import Weights.MomentGen
public import Records.BandLower

/-! A uniform positive probability of staying above the critical line when the drift is positive. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2
variable {q t : ℝ}

def ratioShift (q t : ℝ) := exp t * (5/2) * (1-q)

structure Up (q t : ℝ) : Prop where
  bias : Bias q
  hi : Rates.slope < q
  pos : 0 < t
  tau : t < Band.tau
  drift : mg q (-t) < 1
  shift : ratioShift q t < 1

lemma ascending (hq : Bias q) (h : Rates.slope < q) : ∃ t, Up q t := by
  have he : Tendsto (ratioShift q) (𝓝[>] 0) (𝓝 (ratioShift q 0)) := by
    apply Continuous.continuousWithinAt
    unfold ratioShift
    fun_prop
  have hp : ratioShift q 0 < 1 := by
    rw [ratioShift,exp_zero]
    linarith [slope_bounds.1]
  have ht := (mg_small (e := -1) (q := q) (by linarith))
  suffices ∀ᶠ z : ℝ in 𝓝[>] 0, Up q z from this.exists
  filter_upwards [ht, he.eventually (gt_mem_nhds hp), mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds Band.tau_bounds.1), self_mem_nhdsWithin] with t hm hr hτ h₀
  exact ⟨hq,h,h₀,hτ,by simpa using hm,hr⟩

namespace Up

lemma ratio_pos (h : Up q t) : 0 < ratioShift q t :=
  mul_pos (by positivity) h.bias.compl.1

lemma stay (h : Up q t) (n : ℕ) (a : ℝ) : 1 - exp (-t*a) ≤
    prob q (Above Rates.slope 1 a (n := n)) := by
  induction n generalizing a with
  | zero =>
    by_cases ha : 0 ≤ a
    · have he (w : Bits 0) : Above Rates.slope 1 a w ↔ True := by
        simp [Above,ha]
      rw [prob_congr q he,prob_true]
      linarith [exp_pos (-t*a)]
    refine le_trans ?_ (prob_nonneg h.bias _)
    rw [sub_nonpos,one_le_exp_iff]
    nlinarith [h.pos]
  | succ n ih =>
    by_cases ha : 0 ≤ a
    · rw [prob_step]
      simp only [above_step ha,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero,one_mul]
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (ih _) h.bias.1.le)
        (mul_le_mul_of_nonneg_left (ih _) h.bias.compl.1.le))
      rw [mul_add (-t) a,mul_add (-t) a,exp_add,exp_add]
      have hh := mul_le_mul_of_nonneg_left h.drift.le (exp_pos (-t*a)).le
      unfold mg at hh
      linarith only [hh]
    refine le_trans ?_ (prob_nonneg h.bias _)
    rw [sub_nonpos,one_le_exp_iff]
    nlinarith [h.pos]

lemma reserve (h : Up q t) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    c ≤ prob q (Above Rates.slope 1 0 (n := n)) := by
  refine ⟨q*(1-exp (-t*(1-Rates.slope))),mul_pos h.bias.1
    (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.pos)
      slope_bias.compl.1))),?_⟩
  rintro (_|n) hn
  · omega
  rw [prob_step]
  simp only [above_step (le_refl (0:ℝ)),Bool.toNat_true,Nat.cast_one,one_mul,zero_add]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h.stay n _) h.bias.1.le)
    (mul_nonneg h.bias.compl.1.le (prob_nonneg h.bias _))

end Up

end
end Collatz.Weights
