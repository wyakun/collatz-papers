module

public import Collatz.BinaryExit.Tall

/-!
# A logarithmic exceptional interval
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {u K i q q' : ℕ} {X : ℤ}

def width (K i : ℕ) := 11 + 2*K + 2*(i+1)

theorem spread (hq : ¬Tiny X u K q) (hq' : Limited X u i q') :
    q' < q + width K i := by
  by_contra! hh
  rw [Tiny,not_le] at hq
  apply lt_irrefl ((3:ℤ)^u * 3^(2*(i+1)))
  calc
    _ < 100000 * |X| * 3^(q+2*K) * 3^(2*(i+1)) :=
      mul_lt_mul_of_pos_right hq (by positivity)
    _ ≤ (3:ℤ)^11 * |X| * 3^(q+2*K) * 3^(2*(i+1)) := by
      gcongr; norm_num
    _ = |X| * 3^(q + width K i) := by
      rw [show q + width K i = (11+(q+2*K))+2*(i+1) by unfold width; omega,
        pow_add,pow_add]
      ring
    _ ≤ |X| * 3^q' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hh) (abs_nonneg _)
    _ ≤ _ := hq'

def near (X : ℤ) (u K i q : ℕ) : ℝ :=
  if ¬Tiny X u K q ∧ Limited X u i q then 1 else 0

lemma near_nn (X : ℤ) (u K i q : ℕ) : 0 ≤ near X u K i q := by
  unfold near; split <;> norm_num

end

end Collatz.BinaryExit
