module

public import Collatz.RealDecay.MGF

/-!
# Absorbing the number of times into the exponential tail
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

lemma power_price {x : ℝ} (hx : 0 < x) : x^33 ≤ 33^33 * exp x := by
  have h : x/33 ≤ exp (x/33) := by linarith [add_one_le_exp (x/33)]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ x/33) h 33
  rw [div_pow,← exp_nat_mul,show ((33:ℕ):ℝ)*(x/33)=x by push_cast; ring,
    div_le_iff₀ (by positivity),mul_comm (exp x)] at hs
  exact hs

def errorCost := ((cap:ℝ)+1)*2*33^33*exp (4*cap)
lemma error_pos : 0 < errorCost := by unfold errorCost; positivity

lemma error_bound (n : ℕ) : ((cap:ℝ)*base n+1)*(2*exp (4*cap - (v n:ℝ))) ≤
    errorCost / v n := by
  have hv : (0:ℝ) < v n := by exact_mod_cast v_pos _
  have hm : (1:ℝ) ≤ base n := by exact_mod_cast (base_pos n : 1 ≤ base n)
  have h₁ : (cap:ℝ)*base n+1 ≤ ((cap:ℝ)+1)*(v n:ℝ)^32 := by
    rw [show (v n:ℝ)^32 = base n by
      rw [base,depth,Nat.cast_pow,Nat.cast_pow,← pow_mul]]
    linarith
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [exp_sub,errorCost]
  field_simp
  linarith only [power_price hv]

end

end Collatz.RealDecay
