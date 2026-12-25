module

public import Collatz.Opportunities.Decay
public import Collatz.RunCost.Moment
public import Collatz.Subspace.Scaled
public import Collatz.Moment.Aggregate

/-!
# Exponential moments of a prefix of the free letters
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

variable {n t s : ℕ} {p a : ℝ}

lemma exp_upper (ha : a ≤ 1/2) : exp a ≤ 1+a+2*a^2 := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hh
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-a)
  nlinarith only [hh,mul_nonneg (sq_nonneg a) (show 0 ≤ 1-2*a by linarith)]

lemma generating (p a : ℝ) (n : ℕ) :
    E p (fun w : Bits n => exp (a*count w)) = (1+p*(exp a-1))^n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [E_step]
    simp only [count_step,Bool.toNat_true,Bool.toNat_false,Nat.zero_add,Nat.cast_add,
      Nat.cast_one,mul_add,mul_one,exp_add,E_mul,ih]
    ring

theorem exponential (p a : ℝ) (ht : t ≤ n) :
    E p (fun w : Bits n => exp (a*ones w t)) = (1+p*(exp a-1))^t := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [E_append]
  simp only [ones_append_left _ _ le_rfl,E_const]
  exact generating p a t

lemma centered_exp (hp : Bias p) (ht : t ≤ n) (ha : a ≤ 1/2) :
    E p (fun w : Bits n => exp (a*((ones w t:ℝ)-p*t))) ≤ exp (2*a^2*(p*t)) := by
  have h0 : 0 ≤ 1+p*(exp a-1) := by nlinarith [hp.1,hp.2,exp_pos a]
  have hh : 1+p*(exp a-1) ≤ exp (p*(a+2*a^2)) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left (exp_upper ha) hp.1.le]
  have he (w : Bits n) :
      exp (a*((ones w t:ℝ)-p*t)) = exp (-a*(p*t)) * exp (a*ones w t) := by
    rw [← exp_add]; congr 1; ring
  simp_rw [he]
  rw [E_mul,exponential p a ht]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hh t) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]
  congr 1
  ring

end

end Collatz.Exchange
