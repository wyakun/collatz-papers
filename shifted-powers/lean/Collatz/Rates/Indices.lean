module

public import Collatz.Rates.Minimum

@[expose] public section

namespace Collatz.Rates

open Finset Classical

noncomputable section

variable {n : ℕ}

/-- The sum of the first j increments when we start reading at index i. -/
def cyclicHeight (f : ℕ → ℝ) (i : Fin n) (j : ℕ) :=
  if i.val+j ≤ n then f (i.val+j) - f i else f n - f i + f (i.val+j-n)

theorem good_indices (f : ℕ → ℝ) (hf : f 0 = 0)
    (hs : ∀ i, i < n → f (i+1) ≤ f i + 1) :
    f n ≤ ((univ.filter (fun i : Fin n => ∀ j ≤ n, 0 ≤ cyclicHeight f i j)).card : ℝ) := by
  let I : Fin n → ℝ := fun i => if ∀ j ≤ n, 0 ≤ cyclicHeight f i j then 1 else 0
  have h0 : ∀ i, 0 ≤ I i := by
    intro i
    unfold I
    split <;> norm_num
  have h1 (i : Fin n) (hl : ∀ j, i.val ≤ j → j ≤ n → f i ≤ f j)
      (hr : ∀ j, j ≤ n → f i ≤ f n + f j) : 1 ≤ I i := by
    have hh : ∀ j ≤ n, 0 ≤ cyclicHeight f i j := by
      intro j hj
      unfold cyclicHeight
      split
      · exact sub_nonneg.mpr (hl _ (Nat.le_add_right ..) (by omega))
      linarith only [hr (i.val+j-n) (by omega)]
    unfold I
    rw [ite_eq_left hh]
  simpa only [I,sum_boole] using minimum_count f hf hs I h0 h1

end

end Collatz.Rates
