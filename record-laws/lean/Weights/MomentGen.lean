module

public import Weights.Splitting
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Bernoulli exponential moments about a fixed slope, including the two signs of drift. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates

variable {q a t e : ℝ} {S j : ℕ}

def mg (q t : ℝ) := q*exp (t*(1-Rates.slope))+(1-q)*exp (t*(0-Rates.slope))

lemma mg_pos (hq : Bias q) (t : ℝ) : 0 < mg q t :=
  add_pos (mul_pos hq.1 (exp_pos _)) (mul_pos hq.compl.1 (exp_pos _))

lemma mg_small (h : e*(q-Rates.slope) < 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, mg q (e*t) < 1 := by
  have hd (b : ℝ) : HasDerivAt (fun t => exp (e*t*(b-Rates.slope))) (e*(b-Rates.slope)) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul e).mul_const (b-Rates.slope)).exp)
  have he : HasDerivAt (fun t => mg q (e*t)) (e*(q-Rates.slope)) 0 := by
    rw [show e*(q-Rates.slope) = q*(e*(1-Rates.slope))+(1-q)*(e*(0-Rates.slope)) by ring]
    exact ((hd 1).const_mul q).add ((hd 0).const_mul (1-q))
  filter_upwards [he.tendsto_slope_zero_right.eventually (gt_mem_nhds h),
    self_mem_nhdsWithin] with t ht hp
  have ht' : 0 < t := hp
  rw [smul_eq_mul,zero_add,mul_zero,show mg q 0 = 1 by simp [mg]] at ht
  exact sub_neg.mp (lt_of_mul_lt_mul_left (by rwa [mul_zero]) (by positivity : 0 ≤ t⁻¹))

lemma mg_cost (q t : ℝ) (S : ℕ) :
    E q (fun w : Bits S => exp (t*level w S)) = (mg q t)^S := by
  induction S with
  | zero => simp [level,E_const]
  | succ S ih =>
    rw [E_step]
    simp only [level,height_step _ _ (le_refl S),Bool.toNat_true,Bool.toNat_false,
      Nat.cast_one,Nat.cast_zero,one_mul,mul_add,exp_add]
    rw [E_mul,E_mul,← show (fun w : Bits S => exp (t*level w S)) =
      (fun w => exp (t*height Rates.slope 1 w S)) from rfl,ih,pow_succ]
    unfold mg
    ring

lemma mg_at (q t : ℝ) (hj : j ≤ S) :
    E q (fun w : Bits S => exp (t*level w j)) = (mg q t)^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [E_append]
  simp only [level_left _ _ (le_refl j),E_const,mg_cost]

lemma lower_cost (hq : Bias q) (ht : 0 < t) (a : ℝ) (S : ℕ) :
    prob q (fun w : Bits S => level w S ≤ a) ≤ exp (t*a)*(mg q (-t))^S := by
  rw [← mg_cost,← E_mul,prob]
  apply E_mono hq
  intro w
  split
  · rename_i h
    rw [← exp_add,one_le_exp_iff]
    nlinarith
  positivity

end
end Collatz.Weights
