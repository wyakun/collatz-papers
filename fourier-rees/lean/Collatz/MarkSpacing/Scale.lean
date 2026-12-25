module

public import Collatz.MarkSpacing.Dilation

/-!
# Power scales for one dyadic shell
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

def v (n : ℕ) := 2^n

def depth (n : ℕ) := v n ^ 16

def base (n : ℕ) := depth n ^ 2

def cap : ℕ := 2^34

def width (n : ℕ) : ℝ := (depth n:ℝ) * v n

lemma v_pos (n : ℕ) : 0 < v n := pow_pos (by decide) _

lemma depth_pos (n : ℕ) : 0 < depth n := pow_pos (v_pos n) _

lemma base_pos (n : ℕ) : 0 < base n := pow_pos (depth_pos n) _

lemma v_real (n : ℕ) : (1:ℝ) ≤ v n := by exact_mod_cast (v_pos n : 1 ≤ v n)

lemma v_large (n : ℕ) : n < v n := Nat.lt_pow_self (by decide : 1 < 2)

lemma depth_large (n : ℕ) : (v n:ℝ)^4 ≤ depth n := by
  rw [depth,Nat.cast_pow]
  exact pow_le_pow_right₀ (v_real n) (by decide)

lemma root_base (n : ℕ) : √(base n:ℝ) = depth n := by
  rw [base,Nat.cast_pow,Real.sqrt_sq (by positivity)]

lemma depth_le_base (n : ℕ) : depth n ≤ base n := by
  rw [base,sq]
  exact Nat.le_mul_of_pos_right _ (depth_pos _)

lemma base_power (n : ℕ) : base n = 2^(32*n) := by
  rw [base,depth,v,← pow_mul,← pow_mul]
  congr 1
  ring

lemma target (n : ℕ) : (4:ℝ)^(12*n) = (v n:ℝ)^24 := by
  rw [v,Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul]
  congr 1
  ring

lemma target_le (n : ℕ) : (4:ℝ)^(12*n) ≤ base n := by
  rw [target,base,depth,Nat.cast_pow,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ (v_real n) (by decide)

end

end Collatz.MarkSpacing
