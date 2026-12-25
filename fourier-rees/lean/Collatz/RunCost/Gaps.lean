module

public import Collatz.Moment.Packing

/-!
# The cost of completed black runs
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

/-- Number of black points just before time j, truncated at time zero. -/
def gap (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if w j then 0 else gap w j + 1

def charge (g : ℕ) := 1+Real.log (1+g)

def bill (w : ℕ → Bool) (j : ℕ) := if w j then charge (gap w j) else 0

def cost (w : ℕ → Bool) (n : ℕ) := ∑ j ∈ range n, bill w j

def shift (w : ℕ → Bool) (m j : ℕ) := w (m+j)

variable {n m : ℕ} {w w' : ℕ → Bool}

lemma charge_one (g : ℕ) : 1 ≤ charge g :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

lemma charge_mono : Monotone charge := by
  intro i j h
  unfold charge
  gcongr

lemma bill_nonneg (w : ℕ → Bool) (j : ℕ) : 0 ≤ bill w j := by
  unfold bill
  split
  · exact zero_le_one.trans (charge_one _)
  exact le_rfl

lemma nonneg (w : ℕ → Bool) (n : ℕ) : 0 ≤ cost w n :=
  sum_nonneg fun j _ => bill_nonneg w j

lemma mono (w : ℕ → Bool) : Monotone (cost w) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => bill_nonneg w _

lemma cost_succ (w : ℕ → Bool) (n : ℕ) :
    cost w (n+1) = cost w n + bill w n := sum_range_succ _ _

lemma gap_eq (h : ∀ j < n, w j = w' j) : gap w n = gap w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gap,gap,h n (by omega),ih (fun j hj => h j (by omega))]

lemma cost_eq (h : ∀ j < n, w j = w' j) : cost w n = cost w' n := by
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [bill,bill,h j hj,gap_eq (n := j) (fun i hi => h i (by omega))]

lemma gap_le (w : ℕ → Bool) (j : ℕ) : gap w j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [gap]; split <;> omega

end

end Collatz.RunCost
