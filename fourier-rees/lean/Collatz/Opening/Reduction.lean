module

public import Collatz.Opening.Discount

/-!
# A uniform renewal bound for every sparse bias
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

def discount : ℝ := 20000

lemma discount_pos : 0 < discount := by norm_num [discount]

lemma discount_bound : (exp (-discount/2)*(10/9))*2220 ≤ 1/2 := by
  rw [neg_div,exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  unfold discount
  linarith only [add_one_le_exp ((20000:ℝ)/2)]

theorem start_bound (hp : Bias p) (hp' : p ≤ 1/8) : StartBound p discount := by
  intro H N hn u e k
  apply le_trans _ discount_bound
  apply le_trans _ (mul_le_mul_of_nonneg_left (errors_sum hp hp' hn u e k)
    (by positivity : 0 ≤ exp (-discount/2)*(10/9)))
  rw [mul_sum]
  refine sum_le_sum fun L _ => ?_
  rw [← E_mul]
  exact E_mono hp (reduction (by norm_num [discount]) p L u e k)

theorem renewal (hp : Bias p) (hp' : p ≤ 1/8)
    (hm : H ≤ M) (hd : 2*H ≤ D) (hn : 2*D ≤ N) (u e : ℕ) (k : ℤ) :
    E p (whole p discount M H D u e k (N:=N)) ≤ 2 :=
  iterate hp discount_pos.le (start_bound hp hp') M H hm D hd N hn u e k

end

end Collatz.Opening
