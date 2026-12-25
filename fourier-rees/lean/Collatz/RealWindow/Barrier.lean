module

public import Collatz.RealWindow.Slow

/-!
# The time limit from the centered barrier estimate
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {n : ℕ} {p d z : ℝ} {P : Point}

def slowFactor (d : ℝ) := Barrier.factor (2*log 4) (varianceFloor d)

lemma slowFactor_pos (hd : 0 < d) : 0 < slowFactor d :=
  one_pos.trans_le (Barrier.factor_ge (by have := log4_pos; positivity) (variance_pos hd))

theorem slow_bound (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (h : Good p z n P) (hz : 0 ≤ z) :
    prob p (fun y : Future n => ¬Fast y) ≤ 46*slowFactor d / v n := by
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  have hh := (Barrier.barriers hp rfl (depth_pos n) (by positivity : (0:ℝ) ≤ 40*v n)
    A_small A_upper (variance_pos hd) (variance_factor hd h₁ h₂)).2
  refine (prob_mono hp (fun y hy j _ hj => slow_below h hz hy j hj)).trans (hh.trans ?_)
  rw [mul_div_right_comm,mul_div_right_comm 46]
  exact mul_le_mul_of_nonneg_right (ratio_bound _) (slowFactor_pos hd).le

end

end Collatz.RealWindow
