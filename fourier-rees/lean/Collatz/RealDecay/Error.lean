module

public import Collatz.RealDecay.Tilt

/-!
# The exponential moment at one prefix
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

variable {N t H n : ℕ} {p : ℝ}

lemma exponent (hp : Bias p) (ht : t ≤ cap*base n) :
    2*(tilt n)^2*(p*(2*t:ℕ)) ≤ 4*cap := by
  have hd : (0:ℝ) < depth n := by exact_mod_cast depth_pos _
  have hl : (t:ℝ) ≤ (cap:ℝ)*(depth n:ℝ)^2 := by
    unfold base at ht
    exact_mod_cast ht
  rw [tilt]
  push_cast
  field_simp
  nlinarith only [hl,mul_le_mul_of_nonneg_right hp.2.le (Nat.cast_nonneg (α:=ℝ) t)]

lemma shock_mean (hp : Bias p) (hm : 2 ≤ base n)
    (ht : t ≤ cap*base n) (hN : 2*t ≤ N) :
    E p (fun x : Bits N => shock p n t x) ≤ 2*exp (4*cap - (v n:ℝ)) := by
  have h₁ := Exchange.centered_exp hp hN (tilt_small hm)
  have h₂ := Exchange.centered_exp hp hN (show -tilt n ≤ 1/2 by linarith [tilt_pos n])
  rw [neg_sq] at h₂
  unfold shock
  rw [E_mul,E_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le).trans ?_
  rw [← two_mul,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact exp_le_exp.mpr (by linarith only [exponent hp ht])

end

end Collatz.RealDecay
