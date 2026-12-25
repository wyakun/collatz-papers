module

public import Collatz.Watch.Main
public import Collatz.Digits.Fresh
public import Collatz.Rates.Atoms

/-!
# Binomial smoothing with the variance retained
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p : ℝ} {n : ℕ}

def sd (p : ℝ) (n : ℕ) := Real.sqrt (((n:ℝ)+1)*varBit p)

lemma sd_pos (hp : Bias p) (n : ℕ) : 0 < sd p n :=
  Real.sqrt_pos.2 (mul_pos (by positivity) (varBit_pos hp))

lemma sd_sq (hp : Bias p) (n : ℕ) :
    sd p n^2 = ((n:ℝ)+1)*varBit p :=
  Real.sq_sqrt (mul_nonneg (by positivity) (varBit_pos hp).le)

lemma dev_bound (hp : Bias p) (n : ℕ) :
    E p (fun x : Bits (n+1) => |dev p x|) ≤ sd p n := by
  have h (x : Bits (n+1)) : (2*sd p n)*|dev p x| ≤ dev p x^2 + sd p n^2 := by
    nlinarith [sq_nonneg (|dev p x|-sd p n),sq_abs (dev p x)]
  have ht := E_mono hp h
  rw [E_mul,E_add,E_const,variance,Nat.cast_succ,← sd_sq hp] at ht
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) (sd_pos hp n))
  nlinarith only [ht]

theorem atom_bound (hp : Bias p) (n k : ℕ) : atom p n k ≤ 1 / sd p n := by
  apply (le_div_iff₀ (sd_pos hp n)).2
  apply le_of_mul_le_mul_left _ (sd_pos hp n)
  rw [mul_one,mul_comm _ (sd p n),← mul_assoc,← sq,sd_sq hp,atom_formula]
  refine le_trans (E_mono hp ?_) (dev_bound hp n)
  intro x
  split <;> simp [le_abs_self]

theorem advance (hp : Bias p) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) (n : ℕ) :
    E p (fun x : Bits n => f (count x)) ≤
      E p (fun x : Bits n => f (count x+1)) + 1 / sd p n := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (sd_pos hp n)]
  apply le_of_mul_le_mul_left _ (sd_pos hp n)
  rw [mul_one,mul_comm _ (sd p n),← mul_assoc,← sq,sd_sq hp,← neg_sub, mul_neg,← E_sub, ← stein]
  have h : E p (fun x : Bits (n+1) => dev p x * f (count x)) ≥
      E p (fun x : Bits (n+1) => (-1)*|dev p x|) := by
    apply E_mono hp
    intro x
    have hm := mul_le_mul_of_nonneg_left (hf (count x)) (abs_nonneg (dev p x))
    rw [← abs_mul,mul_one] at hm
    linarith [(abs_le.mp hm).1]
  rw [E_mul] at h
  linarith only [h,dev_bound hp n]

end

end Collatz.BinaryExit
