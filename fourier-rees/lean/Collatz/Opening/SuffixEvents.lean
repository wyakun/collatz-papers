module

public import Collatz.Opening.Prefix

/-!
# Rare events of the suffix remain rare in the original word
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

theorem segment_add (g : Grid) (m t : ℕ) :
    segment g (m+t) = segment (segment g m) t := by
  apply Watch.grid_ext <;> intro i <;> simp only [RunCost.segment,Nat.add_assoc]

lemma rare_after {m : ℕ} {a : Bits (2*m)} {y : Bits N}
    (h : Rare K (u-count a) (e+2*m) k y t) :
    Rare K u e k (Fin.append a y) (m+t) := by
  have hs := h.start
  have hw (i : ℕ) : White (grid u e (Fin.append a y)) k (m+i) ↔
      White (grid (u-count a) (e+2*m) y) k i := by
    rw [← Watch.restart]
    rfl
  refine ⟨by omega,?_,?_,(hw t).mpr h.white,?_⟩
  · intro j hj ht
    have hm : m ≤ j := by omega
    rw [← Nat.add_sub_of_le hm,hw]
    exact h.black _ (by omega) (by omega)
  · rw [show m+t-tail K=m+(t-tail K) by omega,mul_add,mul_add,
      Watch.ones_after,Watch.ones_after,h.zero]
  rw [segment_add,Watch.restart]
  exact h.few

lemma score_mono {P Q : Prop} (h : P → Q) : score P ≤ score Q := by
  by_cases hp : P
  · exact (score_le _).trans_eq (score_of (h hp)).symm
  rw [score,ite_eq_right hp]
  exact score_ge _

lemma score_zero {P : Prop} (h : ¬P) : score P = 0 := ite_eq_right h

end

end Collatz.Opening
