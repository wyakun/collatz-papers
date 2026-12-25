module

public import Collatz.Opening.SuffixEvents

/-!
# Retaining all later penalties under a cut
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

theorem number_cut {m : ℕ} (K H u e : ℕ) (k : ℤ) (a : Bits (2*m)) (y : Bits N) :
    number K (min m H) u e k (Fin.append a y) +
      number K (H-m) (u-count a) (e+2*m) k y ≤
      number K H u e k (Fin.append a y) := by
  rcases le_total m H with he|he
  · rw [min_eq_left he]
    have hh := sum_range_add (f:=fun t => score (Rare K u e k (Fin.append a y) t)) m (H-m)
    rw [Nat.add_sub_of_le he] at hh
    unfold number
    rw [hh]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => score_mono rare_after)
  rw [min_eq_right he,Nat.sub_eq_zero_of_le he]
  simp [number]

theorem penalty_cut {m : ℕ} (p : ℝ) (M H u e : ℕ) (k : ℤ) (a : Bits (2*m)) (y : Bits N) :
    penalty p M (min m H) u e k (Fin.append a y) +
      penalty p M (H-m) (u-count a) (e+2*m) k y ≤
      penalty p M H u e k (Fin.append a y) := by
  unfold penalty
  rw [← sum_add_distrib]
  refine sum_le_sum fun K _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (number_cut K H u e k a y) (by positivity)

end

end Collatz.Opening
