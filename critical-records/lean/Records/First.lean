module

public import Records.Flow

/-! First moment of the intercept on a first crossing. No survival assumption is made here. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Collatz.Bridge (decay decay_pos)
open Real

variable {h R : ℝ} {n : ℕ}

def inputCost (R : ℝ) := 32*constantB^2*(R+1)*visits*totalDecay

lemma inputCost_pos (hr : 0 ≤ R) : 0 < inputCost R := by
  have := constantB_pos
  have ht := total_pos
  have hv := visits_pos
  unfold inputCost
  positivity

def damp (R : ℝ) := exp (log 3 * (-R))

theorem first_moment (hR : 0 ≤ R) (hh : 0 ≤ h) (n : ℕ) :
    E slope (fun w : Bits n => if dropAt R w then flow h w n else 0) ≤
      damp R * h * prob slope (dropAt R (n := n)) + inputCost R * decay n := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  have hc := constantB_pos
  have hv := visits_pos
  have he (w : Bits n) :
      (if dropAt R w then flow h w n else 0) ≤
      damp R*h*(if dropAt R w then 1 else 0) + ∑ j ∈ range n, visit R j w := by
    by_cases hx : dropAt R w
    · rw [ite_eq_left hx,ite_eq_left hx,mul_one,flow_expansion w le_rfl]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hx.1.le hl.le)) hh
      apply sum_le_sum
      intro j _
      rw [term,visit,ite_eq_left hx]
      exact mul_le_of_le_one_left (exp_pos _).le (by linarith [(input_bounds w j).2])
    simp [hx,visit]
  apply (E_mono slope_bias he).trans
  rw [E_add,E_mul,E_sum]
  apply add_le_add le_rfl
  apply le_trans (sum_le_sum (fun j hj => visit_bound hR (mem_range.mp hj)))
  let K := 2*constantB^2*(R+1)*visits
  calc
    _ = K * ∑ j ∈ range n, decay j * decay (n-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold K visitFactor
      ring
    _ ≤ K * (16 * totalDecay * decay n) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
      apply le_trans _ (convolution n)
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (decay_pos _).le (decay_pos _).le)
    _ = _ := by unfold K inputCost; ring

end
end Collatz.B2
