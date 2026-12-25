module

public import Collatz.Opening.Errors

/-!
# The total first-piece price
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

theorem reduction (hb : 8 ≤ b) (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :
    initial p b L u e k x ≤ (exp (-b/2)*(10/9))*errors p L u e k x := by
  rw [initial,mul_assoc]
  by_cases hf : First (grid u e x) k L
  · rw [ite_eq_left hf]
    by_cases h : Normal p L u e k x
    · apply (hf.fee_le hb p (h.paid hb)).trans
      rw [slope,exp_log (by norm_num)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by norm_num)
        (hf.ordinary p)) (exp_pos _).le
    exact (hf.unconditional hb p).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf.exceptional h) (by norm_num)) (exp_pos _).le)
  rw [ite_eq_right hf]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (errors_nn _ _ _ _ _ _))

lemma first_price_sum (hp : Bias p) (H N u e : ℕ) (k : ℤ) :
    (∑ L ∈ range H, E p (fun x : Bits N => score (First (grid u e x) k L))) ≤ 1 := by
  rw [← E_sum]
  exact (E_mono hp (fun x : Bits N => first_sum (grid u e x) k H)).trans_eq (E_const p 1)

theorem errors_sum (hp : Bias p) (hp' : p ≤ 1/8)
    (hn : 4*H ≤ N) (u e : ℕ) (k : ℤ) :
    (∑ L ∈ range H, E p (errors p L u e k (N:=N))) ≤ 2220 := by
  simp only [show ∀ L, errors p L u e k (N:=N) = fun x =>
      score (First (grid u e x) k L) + realCost L u e k x + loss p L u e k x from
        fun _ => rfl,E_add,sum_add_distrib]
  linarith only [real_sum hp hp' hn u e k,binary_sum hp (by linarith) hn u e k,
    first_price_sum hp H N u e k]

end

end Collatz.Opening
