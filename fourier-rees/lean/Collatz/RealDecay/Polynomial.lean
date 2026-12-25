module

public import Collatz.RealDecay.Total

/-!
# Total cost of the two exceptional events
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

variable {H N i n u e : ℕ} {p C d β : ℝ} {k : ℤ}

def allCandidates (p : ℝ) (n H : ℕ) (z : ℝ) (x : Bits N) :=
  RealWindow.total n (max 0 z) (candidates p (max 0 z) n H) x

lemma candidates_nn (p : ℝ) (n H : ℕ) (z : ℝ) (x : Bits N) :
    0 ≤ allCandidates p n H z x := RealWindow.total_nn _ _ _ _

def allowance (p β : ℝ) (n H : ℕ) (z : ℝ) (x : Bits N) :=
  deviations p n H x + allCandidates p n H z x + exp (-(β/20)*n)

lemma allowance_nn (p β : ℝ) (n H : ℕ) (z : ℝ) (x : Bits N) :
    0 ≤ allowance p β n H z x :=
  add_nonneg (add_nonneg (deviations_nn _ _ _ _) (candidates_nn _ _ _ _ _)) (exp_pos _).le

def budget (d : ℝ) := errorCost+futureCost d

lemma budget_pos (hd : 0 < d) : 0 < budget d := add_pos error_pos (futureCost_pos hd)

theorem allowance_mean (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hm : 2 ≤ base n) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    (hN : 6*H ≤ N) (z β : ℝ) :
    E p (fun x : Bits N => allowance p β n H z x) ≤
      budget d / v n + exp (-(β/20)*n) := by
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  have hu := (deviations_mean hp hm hN).trans (error_bound n)
  have hx := cost_bound hd h₁ h₂ hm hC hb hn (le_max_left 0 z) hN
  unfold allowance
  rw [E_add,E_add,E_const,budget,add_div]
  exact add_le_add_left (add_le_add hu hx) _

end

end Collatz.RealDecay
