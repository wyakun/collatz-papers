module

public import Collatz.Opening.RealSum

/-!
# Binary exits outside the sliding count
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

structure Miss (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) : Prop where
  first : First (grid u e x) k L
  positive : 1 ≤ index L
  few : 4*seen (grid u e x) k (stop L) < index L
  outside : ¬Counted p L u e k x
  binary : ¬divides L u e k

def loss (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  boost L * score (Miss p L u e k x)

lemma loss_nn (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :
    0 ≤ loss p L u e k x := mul_nonneg (boost_pos L).le (score_ge _)

lemma Miss.boundary (h : Miss p L u e k x) (hn : 2*L ≤ N) :
    ∃ t, L = t+1 ∧ Break (numerator (3^u) (2^e) k) t := by
  cases L with
  | zero => have := h.positive; have := index_bound 0; omega
  | succ t => exact ⟨t,rfl,h.first.break_at hn h.binary⟩

lemma Miss.dim (h : Miss p (t+1) u e k x) (hn : 2*(t+1) ≤ N) :
    BinaryExit.dim u e k t (index (t+1)) x :=
  ⟨fun j hj => h.first.visible hn j (by omega),h.few⟩

lemma loss_le (p : ℝ) (hn : 2*(t+1) ≤ N) (u e : ℕ) (k : ℤ) (x : Bits N) :
    loss p (t+1) u e k x ≤ boost (t+1)*BinaryExit.indicator u e k t (index (t+1)) x := by
  apply mul_le_mul_of_nonneg_left _ (boost_pos _).le
  by_cases h : Miss p (t+1) u e k x
  · exact (score_le _).trans_eq (ite_eq_left (h.dim hn)).symm
  rw [score_zero h]
  exact BinaryExit.indicator_nn _ _ _ _ _ _

end

end Collatz.Opening
