module

public import Collatz.BinaryExit.Bound

/-!
# Digit count and variance at a common dyadic scale
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p d : ℝ} {t K i : ℕ}

def testLength (i : ℕ) := i/512

lemma waste (hK : testLength i = K) :
    (4:ℝ)^(K+1) + (width K i:ℝ) ≤ 1104 * 4^K := by
  have h : width K i ≤ 1100*(K+1) := by
    unfold width
    unfold testLength at hK
    omega
  have ht : K+1 ≤ 4^K := Nat.succ_le_of_lt (Nat.lt_pow_self (by decide))
  have hn := h.trans (Nat.mul_le_mul_left 1100 ht)
  rw [pow_succ]
  have he : (width K i:ℝ) ≤ 1100*4^K := by exact_mod_cast hn
  linarith

lemma root_scale (hi : Nat.log 2 (t+2) = i) (hK : testLength i = K) :
    ((4:ℝ)^(2*K)) ^ 2 ≤ √((t:ℝ)+2) := by
  have hn : (2:ℕ)^(16*K) ≤ t+2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 16*K ≤ Nat.log 2 (t+2) by unfold testLength at hK; omega)).trans
      (Nat.pow_log_le_self _ (by omega))
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul,← pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul,
    show 2*(2*K*(2*2)) = 16*K by ring]
  exact_mod_cast hn

lemma scale_sd (hp : Bias p)
    (hi : Nat.log 2 (t+2) = i) (hK : testLength i = K)
    (hv : d^2 ≤ √((t:ℝ)+2) * varBit p) :
    d*(4:ℝ)^(2*K) ≤ sd p (2*(t+1)) := by
  apply le_of_sq_le_sq _ (sd_pos hp _).le
  rw [mul_pow,sd_sq hp]
  calc
    _ ≤ (√((t:ℝ)+2) * varBit p)*√((t:ℝ)+2) :=
      mul_le_mul hv (root_scale hi hK) (by positivity) (by have := varBit_pos hp; positivity)
    _ = ((t:ℝ)+2)*varBit p := by
      rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by push_cast; linarith) (varBit_pos hp).le

end

end Collatz.BinaryExit
