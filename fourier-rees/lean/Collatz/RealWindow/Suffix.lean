module

public import Collatz.RealWindow.Partition

/-!
# Averaging the future against the original crossing probabilities
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {n N : ℕ} {C p z d : ℝ}

def total (n : ℕ) (z : ℝ) (S : Finset Point) (x : Bits N) :=
  ∑ P ∈ S, entry n z P x

lemma total_nn (n : ℕ) (z : ℝ) (S : Finset Point) (x : Bits N) :
    0 ≤ total n z S x := sum_nonneg (fun _ _ => entry_nn _ _ _ _)

theorem total_mean (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hm : 2 ≤ base n) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    (S : Finset Point) (h : ∀ P ∈ S, Good p z n P)
    (hz : 0 ≤ z) (hs : ∀ P ∈ S, 2*P.1+2*depth n ≤ N) :
    E p (fun x : Bits N => total n z S x) ≤ futureCost d / v n := by
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  rcases S.eq_empty_or_nonempty with rfl|⟨R,hR⟩
  · simp only [total,sum_empty,E_const]
    exact div_nonneg (futureCost_pos hd).le (by positivity)
  have hm' (P : Point) (hP : P ∈ S) : 2*P.1 ≤ N := by have := hs P hP; omega
  have he := E_mono hp (one_future hd h₁ h₂ hm hC hb hn S h hm')
  rw [E_add,E_const,E_sum _ S (fun P (y : Future n) => cross p z P * test z P y)] at he
  unfold total
  rw [E_sum _ S (fun P x => entry n z P x),
    sum_congr rfl (fun P hP => entry_mean (z:=z) (p:=p) (P:=P) (hs P hP))]
  refine he.trans ?_
  rw [futureCost,add_div]
  apply add_le_add_left
  refine le_trans ?_ (slow_bound hd h₁ h₂ (h R hR) hz)
  apply E_mono hp
  intro y
  by_cases hy : Fast y <;> simp [slow,hy]

end

end Collatz.RealWindow
