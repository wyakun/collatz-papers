module

public import Collatz.Opening.Pieces

/-!
# The first piece and a restarted suffix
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

lemma initial_prefix (p b : ℝ) (L u e : ℕ) (k : ℤ) (a : Bits (2*stop L)) (y : Bits N) :
    initial p b L u e k (Fin.append a y) = initial p b L u e k a := by
  by_cases h : First (grid u e a) k L
  · rw [initial,initial,ite_eq_left h,ite_eq_left ((first_prefix L u e k a y).mpr h),
      fee,fee,credit_prefix,(Watch.prefix_eq u e k a y).seen_eq]
  rw [initial,initial,ite_eq_right h,ite_eq_right ((first_prefix L u e k a y).not.mpr h)]

theorem product (hl : L < H) (hm : H ≤ M) (hd : 2*H ≤ D)
    (p b : ℝ) (u e : ℕ) (k : ℤ) (a : Bits (2*stop L)) (y : Bits N) :
    piece p b L M H D u e k (Fin.append a y) ≤ initial p b L u e k a *
      whole p b M (H-stop L) (D-stop L) (u-count a) (e+2*stop L) k y := by
  rw [← initial_prefix p b L u e k a y,piece,initial]
  split
  next h =>
    have hh := h.cost H
    rw [Watch.restart] at hh
    have hw := Watch.seen_add (grid u e (Fin.append a y)) k (stop L) (D-stop L)
    rw [Nat.add_sub_of_le (remainder hl hd).1,Watch.restart] at hw
    rw [whole,fee,whole,← exp_add,hw,Nat.cast_add]
    apply exp_le_exp.mpr
    linarith only [hh,penalty_restart hl hm p a y h]
  rw [zero_mul]

end

end Collatz.Opening
