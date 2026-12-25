module

public import Collatz.Sliding.Packing

/-!
# The initial loss and the total number of test hits
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

variable {u e t t' K H m D N : ℕ} {k : ℤ} {x : Bits N} {p : ℝ}

theorem targets (p : ℝ) (K H u e : ℕ) (k : ℤ) (x : Bits N)
    (hd : 2*H ≤ D) (hn : 2*D ≤ N) :
    span K * number K H u e k x ≤ (size p K:ℝ) + total p K D (hit K u e k x) := by
  have he := (card_le_card (cover p K H u e k x hd hn)).trans (card_union_le _ _)
  rw [packing,card_range] at he
  rw [number_eq,testing_card]
  have hu : smooth p K ≤ size p K := by rw [size_eq]; omega
  exact_mod_cast he.trans (Nat.add_le_add_right hu _)

def whites (D : ℕ) (g : Grid) (k : ℤ) := (range D).filter (White g k)

lemma whites_eq (D : ℕ) (g : Grid) (k : ℤ) :
    seen g k D = (whites D g k).card := by
  have hh := sum_boole (R := ℕ) (White g k) (range D)
  rw [Nat.cast_id] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun i _ => ?_
  unfold White
  cases whiteAt g δ k i <;> simp

def before (K t : ℕ) := Ico (t+1-(tail K+span K)) (t+1)

lemma before_size (K t : ℕ) : (before K t).card ≤ 2*span K := by
  have := tail_le K
  rw [before,Nat.card_Ico]
  omega

end

end Collatz.Sliding
