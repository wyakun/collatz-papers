module

public import Collatz.Sliding.Weight

/-!
# Summable weights for the full set of scales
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

lemma geometric_eq (z : ℝ) (m : ℕ) :
    (1-z) * (∑ i ∈ range m, ((i:ℝ)+1)*z^i) =
      (∑ i ∈ range m, z^i) - m*z^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ]
    ring

lemma geometric_price {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) (m : ℕ) :
    (∑ i ∈ range m, ((i:ℝ)+1)*z^i) ≤ 1/(1-z)/(1-z) := by
  rw [le_div_iff₀ (by linarith),mul_comm,geometric_eq]
  exact (sub_le_self _ (by positivity)).trans (Watch.geometric hz hl m)

def scales (p : ℝ) (M : ℕ) := (range (M+1)).filter (Active p)

lemma scales_iff {p : ℝ} {M K : ℕ} : K ∈ scales p M ↔ K ≤ M ∧ Active p K := by
  simp only [scales,mem_filter,mem_range,Nat.lt_succ_iff]

lemma scales_price {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) (p : ℝ) (M : ℕ) :
    (∑ K ∈ scales p M, ((K:ℝ)+1)*z^K) ≤ 1/(1-z)/(1-z) := by
  refine le_trans ?_ (geometric_price hz hl (M+1))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem weight_sum {p : ℝ} (hp : Bias p) (M : ℕ) :
    (∑ K ∈ scales p M, weight p K) ≤ 20 := by
  refine le_trans (sum_le_sum fun _K hK => weight_bound hp (scales_iff.mp hK).2) ?_
  rw [← mul_sum]
  have h := scales_price (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) p M
  linarith only [h]

theorem rate_sum (p : ℝ) (M : ℕ) :
    (∑ K ∈ scales p M, ((K:ℝ)+1)*rate K) ≤ 100 := by
  have h := scales_price (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) p M
  unfold rate
  linarith only [h]

end

end Collatz.Sliding
