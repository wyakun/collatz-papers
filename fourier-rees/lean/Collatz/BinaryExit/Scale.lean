module

public import Collatz.BinaryExit.Separation

/-!
# A uniform geometric estimate, including sparse long runs
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p d : ℝ} {i K t n u e : ℕ} {k : ℤ}

def factor (d : ℝ) := 4/3 + 1104/d

lemma factor_pos (hd : 0 < d) : 0 < factor d := by
  unfold factor
  positivity

theorem loss_bound (hp : Bias p) (hd : 0 < d)
    (hi : Nat.log 2 (t+2) = i) (hK : testLength i = K)
    (hv : d^2 ≤ √((t:ℝ)+2) * varBit p) :
    loss p t i K ≤ factor d * (9/10:ℝ)^K := by
  rw [loss,factor,add_mul]
  apply add_le_add_right
  calc
    _ ≤ 1104 * (4:ℝ)^K / (d*4^(2*K)) :=
      div_le_div₀ (by positivity) (waste hK) (by positivity) (scale_sd hp hi hK hv)
    _ = 1104/d * (1/4:ℝ)^K := by
      rw [div_pow,one_pow,Nat.mul_comm 2 K,pow_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by norm_num) _) (by positivity)

/-- Corollary 4.4 at each prescribed suffix, before averaging it. -/
theorem dim_decay_fixed (hp : Bias p) (hd : 0 < d)
    (hb : Break (numerator (3^u) (2^e) k) t)
    (y : Bits n) (hi : Nat.log 2 (t+2) = i)
    (hv : d^2 ≤ √((t:ℝ)+2) * varBit p) :
    E p (fun x : Bits (2*(t+1)) =>
      indicator u e k t (testLength i) (Fin.append x y)) ≤
      factor d * (9/10:ℝ)^testLength i :=
  (dim_bound_fixed hp y hb hi _).trans (loss_bound hp hd hi rfl hv)

theorem dim_decay (hp : Bias p) (hd : 0 < d)
    (hb : Break (numerator (3^u) (2^e) k) t)
    (ht : 2*(t+1) ≤ n) (hi : Nat.log 2 (t+2) = i)
    (hv : d^2 ≤ √((t:ℝ)+2) * varBit p) :
    E p (indicator u e k t (testLength i) (n:=n)) ≤ factor d * (9/10:ℝ)^testLength i :=
  (dim_bound hp ht hb hi _).trans (loss_bound hp hd hi rfl hv)

lemma sparse_variance (hp' : p ≤ 1/2) (hv : 1 ≤ p * √((t:ℝ)+2)) :
    (1/2:ℝ)^2 ≤ √((t:ℝ)+2) * varBit p := by
  unfold varBit
  nlinarith only [mul_le_mul hv (show 1/2 ≤ 1-p by linarith)
    (by norm_num) (by linarith)]

theorem sparse_decay_fixed (hp : Bias p) (hp' : p ≤ 1/2)
    (hb : Break (numerator (3^u) (2^e) k) t)
    (y : Bits n) (hi : Nat.log 2 (t+2) = i)
    (hv : 1 ≤ p * √((t:ℝ)+2)) :
    E p (fun x : Bits (2*(t+1)) =>
      indicator u e k t (testLength i) (Fin.append x y)) ≤
      factor (1/2) * (9/10:ℝ)^testLength i :=
  dim_decay_fixed hp (by norm_num) hb y hi (sparse_variance hp' hv)

theorem sparse_decay (hp : Bias p) (hp' : p ≤ 1/2)
    (hb : Break (numerator (3^u) (2^e) k) t)
    (ht : 2*(t+1) ≤ n) (hi : Nat.log 2 (t+2) = i)
    (hv : 1 ≤ p * √((t:ℝ)+2)) :
    E p (indicator u e k t (testLength i) (n:=n)) ≤
      factor (1/2) * (9/10:ℝ)^testLength i :=
  dim_decay hp (by norm_num) hb ht hi (sparse_variance hp' hv)

end

end Collatz.BinaryExit
