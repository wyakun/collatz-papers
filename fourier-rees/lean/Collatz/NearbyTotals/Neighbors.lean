module

public import Collatz.NearbyTotals.Backward

/-!
# Lower row and upper column sums
-/

@[expose] public section

namespace Collatz.NearbyTotals

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks

noncomputable section

variable {n T : ℕ} {p : ℝ} {S G : Finset ℕ}

theorem rows (h : Room p n T) (a : ℕ) (ha : a ≤ n)
    (hg : ∀ b, b ≤ n → Near T a b → b ∈ G) :
    T * atom p n a ≤ ∑ b ∈ G, matrix p n T a b := by
  obtain ⟨f,hf,ht⟩ := h.neighbors ha
  have hi : (range T).image f ⊆ G := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact hg _ (ht j hj).1 (ht j hj).2.1
  have he := sum_le_sum_of_injOn (f:=fun _ => atom p n a) (g:=matrix p n T a) f hf hi
    (fun i hi => (ht i hi).2.2.symm.le) (fun _ _ _ => matrix_nn h.bias _ _ _ _)
  simpa only [sum_const,card_range,nsmul_eq_mul] using he

theorem columns (hp : Bias p) (b : ℕ) {C : ℝ}
    (hs : ((S.filter (fun a => Near T a b)).card:ℝ) ≤ C) :
    ∑ a ∈ S, matrix p n T a b ≤ C * (2 * atom p n b) := by
  unfold matrix
  rw [← sum_filter]
  refine le_trans (sum_le_sum (fun _ _ => min_le_right _ _)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (mul_nonneg (by norm_num) (atom_nonneg hp _ _))

end

end Collatz.NearbyTotals
