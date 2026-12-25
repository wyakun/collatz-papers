module

public import Collatz.RealGrid.Past

/-!
# The overshoot and the unrounded future
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N H r t j : ℕ} {k : ℤ} {x : Bits N}

namespace Exit

lemma overshoot (h : Exit x u e k H r t) (ht : 0 < t) :
    value (t,ones x (2*t)) ≤ threshold u e k + B := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have h₁ := h.room
  have h₂ := h.budget
  change position A B x (j+1) ≤ _
  exact (step_bound x (by omega : 2*(j+1) ≤ N)).trans
    (add_le_add (h.event.2.2 j (Nat.lt_succ_self j)) step_le)

lemma over_bound (h : Exit x u e k H r t) (ht : 0 < t) :
    |raw u e k x t| ≤ 3*δ := by
  rw [← h.amplitude,amp]
  have he : value (t,ones x (2*t)) - threshold u e k ≤ log 3 :=
    sub_le_iff_le_add'.mpr (h.overshoot ht)
  have hl := (exp_le_exp.mpr he).trans_eq (exp_log (by norm_num : (0:ℝ) < 3))
  exact (mul_le_mul_of_nonneg_left hl Precision.δ_pos.le).trans_eq (mul_comm _ _)

lemma later (h : Exit x u e k H r t) {n : ℕ} (ht : depth n ≤ t) (hj : j ≤ depth n) :
    |raw u e k x (t+j)| =
      amp (threshold u e k) (t,ones x (2*t)) * exp (walk (future n t x) j) := by
  have h₁ := h.room
  have h₂ := h.budget
  rw [h.amplitude,raw,raw,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _),mul_assoc,← exp_add,future_eq x (by omega) hj]
  rfl

end Exit

end

end Collatz.RealGrid
