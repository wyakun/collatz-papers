module

public import Collatz.MarkSpacing.Price

/-!
# A power saving for a fixed sequence of real marks
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {C d p z : ℝ} {n : ℕ}

def fastCost (d : ℝ) := constant d * ((cap:ℝ)+10)

lemma fastCost_pos (hd : 0 < d) : 0 < fastCost d :=
  mul_pos (constant_pos hd) (by positivity)

theorem estimate (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hm : 2 ≤ base n) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    {a : ℕ → ℝ} (ha : Schedule a (12*n))
    (S : Finset Point) (h : ∀ P ∈ S, Good p z n P)
    (hw : ∀ P ∈ S, 20*whites a (12*n) (amp z P) ≤ n) :
    ∑ P ∈ S, cross p z P ≤ fastCost d / v n := by
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  have hc := inexpensive hp hC hb hn ha S h hw
  have ht (P : Point) (hP : P ∈ S) :
      cross p z P ≤ constant d * U p n := atom hd h₁ h₂ hm (h P hP).lo
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm,fastCost,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hc (constant_pos hd).le

end

end Collatz.MarkSpacing
