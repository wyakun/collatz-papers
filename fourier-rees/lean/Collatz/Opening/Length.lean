module

public import Collatz.Opening.First

/-!
# A test horizon that pays the full run cost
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

def stop (L : ℕ) := L + (index L+1)
def units (L : ℕ) := (index L:ℝ)+1
def slope := Real.log (10/9)
def scale := slope/1024

lemma stop_lt (L : ℕ) : L < stop L := by rw [stop]; omega
lemma stop_le (L : ℕ) : stop L ≤ 2*L+1 := by rw [stop]; have := index_bound L; omega
lemma units_pos (L : ℕ) : 0 < units L := by rw [units]; positivity
lemma slope_pos : 0 < slope := log_pos (by norm_num)
lemma slope_le : slope ≤ 1/8 := by
  unfold slope
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (10/9:ℝ))]
lemma scale_pos : 0 < scale := div_pos slope_pos (by norm_num)

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

lemma remainder (hl : L < H) (hd : 2*H ≤ D) :
    stop L ≤ D ∧ 2*(H-stop L) ≤ D-stop L ∧ H-stop L < H := by
  have := stop_lt L
  have := stop_le L
  omega

theorem First.cost (h : First g k L) (H : ℕ) :
    scale * RunCost.cost (whiteAt g δ k) H ≤ slope*units L +
      scale * RunCost.cost (whiteAt (segment g (stop L)) δ k) (H-stop L) := by
  rw [RunCost.segment_white]
  have hm : potential (whiteAt g δ k) (stop L) ≤ 1024*units L := by
    rw [stop,show L+(index L+1)=L+1+index L by omega]
    apply (first_price _ h.black h.white _).trans
    unfold units
    linarith only [price_bound L,Nat.cast_nonneg (α:=ℝ) (index L)]
  have hx := mul_le_mul_of_nonneg_left
    ((cost_split (whiteAt g δ k) (stop L) H).trans (add_le_add hm le_rfl)) scale_pos.le
  unfold scale at *
  linarith only [hx]

end

end Collatz.Opening
