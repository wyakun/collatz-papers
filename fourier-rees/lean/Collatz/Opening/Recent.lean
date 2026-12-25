module

public import Collatz.Opening.Changes

/-!
# Intermediate exits under a sparse bias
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

theorem intermediate (hp : Bias p) (hn : 2*L ≤ N) (u e : ℕ) (k : ℤ)
    (hr : p*√((L:ℝ)+1) < 1) :
    E p (loss p L u e k (N:=N)) ≤ 2 := by
  by_cases hk : 1 ≤ index L
  · have ha := active_of_short hp hk rfl hr
    unfold loss
    rw [E_mul]
    exact (mul_le_mul_of_nonneg_left (change_mean hp ha hn u e k)
      (boost_pos L).le).trans (ha.rare hp)
  have hz (x : Bits N) : loss p L u e k x = 0 := by
    rw [loss,score_zero (show ¬Miss p L u e k x from fun h => hk h.positive),mul_zero]
  simp only [show loss p L u e k (N:=N) = fun _ => 0 from funext hz,E_const]
  norm_num

lemma inverse_rate (L : ℕ) :
    boost L * (BinaryExit.factor (1/2) * (9/10:ℝ)^index L) = BinaryExit.factor (1/2) := by
  rw [boost,mul_left_comm,← mul_pow]
  norm_num

end

end Collatz.Opening
