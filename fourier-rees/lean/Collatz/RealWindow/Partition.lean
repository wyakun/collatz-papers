module

public import Collatz.RealWindow.Crossings

/-!
# Summing the crossing atoms for a fixed future
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {n N : ℕ} {C p z d : ℝ}

def slow (y : Future n) : ℝ := if ¬Fast y then 1 else 0

theorem one_future (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hm : 2 ≤ base n) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    (S : Finset Point) (h : ∀ P ∈ S, Good p z n P) (hs : ∀ P ∈ S, 2*P.1 ≤ N)
    (y : Future n) :
    ∑ P ∈ S, cross p z P * test z P y ≤ slow y + fastCost d / v n := by
  have hv := fastCost_pos hd
  by_cases hy : Fast y
  · simp only [test,ite_eq_left hy,slow,ite_eq_right (not_not.mpr hy),
      zero_add,mul_ite,mul_one,mul_zero,← sum_filter]
    exact estimate hd h₁ h₂ hm hC hb hn (schedule hy) _
      (fun P hP => h P (mem_filter.mp hP).1) (fun _ hP => (mem_filter.mp hP).2)
  simp only [test,ite_eq_right hy,mul_one,slow,ite_eq_left hy]
  exact le_add_of_le_of_nonneg (cross_sum ⟨hd.trans_le h₁,by linarith⟩ S hs z)
    (by positivity)

def futureCost (d : ℝ) := 46*slowFactor d + fastCost d

lemma futureCost_pos (hd : 0 < d) : 0 < futureCost d :=
  add_pos (mul_pos (by norm_num) (slowFactor_pos hd)) (fastCost_pos hd)

end

end Collatz.RealWindow
