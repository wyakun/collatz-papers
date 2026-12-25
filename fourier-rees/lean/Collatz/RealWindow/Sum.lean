module

public import Collatz.RealWindow.Suffix

/-!
# All admissible candidates before the horizon
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

def candidates (p z : ℝ) (n H : ℕ) :=
  ((range H) ×ˢ (range (2*H+1))).filter (Good p z n)

variable {p z C d : ℝ} {N H n t k : ℕ}

lemma candidate (h : Good p z n (t,k)) (ht : t < H) (hk : k ≤ 2*t) :
    (t,k) ∈ candidates p z n H :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ht,mem_range.mpr (by omega)⟩,h⟩

lemma cost_bound (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hm : 2 ≤ base n) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    (hz : 0 ≤ z) (hN : 6*H ≤ N) :
    E p (fun x : Bits N => total n z (candidates p z n H) x) ≤ futureCost d / v n := by
  refine total_mean hd h₁ h₂ hm hC hb hn _ (fun _ h => (mem_filter.mp h).2) hz ?_
  intro P h
  have ht := mem_range.mp (mem_product.mp (mem_filter.mp h).1).1
  have hl := (mem_filter.mp h).2.lo
  have := depth_le_base n
  omega

lemma total_ge (x : Bits N) (h : Good p z n (t,k)) (ht : t < H)
    (hk : k ≤ 2*t) (he : Event z (t,k) x) (hy : test z (t,k) (future n t x) = 1) :
    1 ≤ total n z (candidates p z n H) x := by
  have hc := candidate h ht hk
  refine le_trans ?_ (single_le_sum (f:=fun P => entry n z P x)
    (fun _ _ => entry_nn _ _ _ _) hc)
  simp [entry,hit,he,hy]

end

end Collatz.RealWindow
