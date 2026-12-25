module

public import Collatz.Opening.Tail

/-!
# Decomposing the renewal weight at the first white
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

def whole (p b : ℝ) (M H D u e : ℕ) (k : ℤ) (x : Bits N) :=
  exp (scale * RunCost.cost (whiteAt (grid u e x) δ k) H -
    b*seen (grid u e x) k D - penalty p M H u e k x)

def fee (p b : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  exp (slope*units L - b*seen (grid u e x) k (stop L) - credit p L u e k x)

def initial (p b : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  if First (grid u e x) k L then fee p b L u e k x else 0

def piece (p b : ℝ) (L M H D u e : ℕ) (k : ℤ) (x : Bits N) :=
  if First (grid u e x) k L then whole p b M H D u e k x else 0

lemma initial_nn (p b : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :
    0 ≤ initial p b L u e k x := by
  rw [initial]
  split
  · exact (exp_pos _).le
  exact le_rfl

lemma upper (p : ℝ) (hb : 0 ≤ b) (M H D u e : ℕ) (k : ℤ) (x : Bits N) :
    whole p b M H D u e k x ≤ 1 + ∑ L ∈ range H, piece p b L M H D u e k x := by
  have hn (L : ℕ) (_ : L ∈ range H) : 0 ≤ piece p b L M H D u e k x := by
    rw [piece]
    split
    · exact (exp_pos _).le
    exact le_rfl
  by_cases he : ∃ L < H, First (grid u e x) k L
  · obtain ⟨L,hl,h⟩ := he
    exact le_trans (show whole p b M H D u e k x = piece p b L M H D u e k x from
      (ite_eq_left h).symm).le ((single_le_sum hn (mem_range.mpr hl)).trans
        (le_add_of_nonneg_left zero_le_one))
  apply le_trans _ (le_add_of_nonneg_right (sum_nonneg hn))
  rw [whole,no_bill _ (all_black he),mul_zero]
  exact exp_le_one_iff.mpr (sub_nonpos.mpr
    ((sub_nonpos.mpr (mul_nonneg hb (by positivity))).trans (penalty_nn _ _ _ _ _ _ _)))

end

end Collatz.Opening
