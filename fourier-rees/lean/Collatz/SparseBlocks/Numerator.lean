module

public import Collatz.SparseBlocks.Ratio

/-!
# The same terminal numerator for neighboring totals
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {K N t u e a b : ℕ} {k : ℤ} {y : Bits N}

theorem common_num (h : Dark K (u-a) e k y t) (h' : Dark K (u-b) e k y t)
    (hn : 2*t ≤ N) (hab : a ≤ b+2*period K) (hba : b ≤ a+2*period K) :
    (grid (u-a) e y).num k (t-1) = (grid (u-b) e y).num k (t-1) := by
  let g := grid (u-max a b) e y
  have h₁ (c : ℕ) (hc : c ≤ max a b) :
      (grid (u-c) e y).num k (t-1) ≡ g.num k (t-1) [ZMOD g.A (t-1)] := by
    refine same_mod (g:=grid (u-c) e y) (g':=g) (j:=t-1) ?_ rfl k
    change (3:ℤ)^(u-max a b-ones y (2*(t-1))) ∣ 3^(u-c-ones y (2*(t-1)))
    exact pow_dvd_pow _ (by omega)
  have hm := (g.powers (t-1) (t-1)).pos.1
  refine mod_eq hm (h.down hn ?_) (h'.down hn ?_)
    ((h₁ a (le_max_left _ _)).trans (h₁ b (le_max_right _ _)).symm) <;> omega

end

end Collatz.SparseBlocks
