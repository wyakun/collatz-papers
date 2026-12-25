module

public import Collatz.Opening.SingleBreak

/-!
# All exceptional observations enter one of two costs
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

open Collatz.Subspace (numerator)
open BinaryExit (Break origin)

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

def errors (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  score (First (grid u e x) k L) + realCost L u e k x + loss p L u e k x

lemma errors_nn (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :
    0 ≤ errors p L u e k x := add_nonneg (add_nonneg (score_ge _)
      (real_nn _ _ _ _ _)) (loss_nn _ _ _ _ _ _)

lemma First.ordinary (hf : First (grid u e x) k L) (p : ℝ) :
    1 ≤ errors p L u e k x := by
  rw [errors,score_of hf]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (real_nn _ _ _ _ _))
    (loss_nn _ _ _ _ _ _)

theorem First.exceptional (hf : First (grid u e x) k L) (h : ¬Normal p L u e k x) :
    boost L ≤ errors p L u e k x := by
  have hl : 4*Watch.seen (grid u e x) k (stop L) < index L :=
    lt_of_not_ge fun he => h (Or.inl he)
  have hi : 1 ≤ index L := by omega
  have hL : 0 < L := hi.trans (index_bound L)
  rw [errors]
  by_cases hd : divides L u e k
  · have he : realCost L u e k x = boost L := by
      rw [realCost,score_of (show 0 < L ∧ First (grid u e x) k L ∧ divides L u e k from ⟨hL,hf,hd⟩),mul_one]
    rw [he]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (score_ge _)) (loss_nn _ _ _ _ _ _)
  have hm : Miss p L u e k x := ⟨hf,hi,hl,fun he => h (Or.inr he),hd⟩
  rw [loss,score_of hm,mul_one]
  exact le_add_of_nonneg_left (add_nonneg (score_ge _) (real_nn _ _ _ _ _))

end

end Collatz.Opening
