module

public import Collatz.RealGrid.Lift

/-!
# Real and modular coordinates before and after exhaustion
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N j : ℕ} {k w : ℤ} {x : Bits N}

theorem Lift.formula (h : Lift u e k x j w) :
    raw u e k x j = (phase (grid u e x) k j + w) * 3^(ones x (2*j)-u) := by
  unfold Lift at h
  rw [raw_eq,h,phase]
  have ha : (grid u e x).A j = (3:ℤ)^(u-ones x (2*j)) := rfl
  rw [ha]
  push_cast
  field_simp
  have he := power_balance u (ones x (2*j))
  linear_combination (((grid u e x).num k j:ℝ) + 3^(u-ones x (2*j))*(w:ℝ))*he

lemma Lift.size (h : Lift u e k x j w) :
    |phase (grid u e x) k j + w| ≤ |raw u e k x j| := by
  rw [h.formula,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by
    rw [abs_of_pos (by positivity)]
    exact one_le_pow₀ (by norm_num))

lemma Lift.translate (h : Lift u e k x j w) :
    ∃ m : ℤ, raw u e k x j = phase (grid u e x) k j + m := by
  rw [h.formula]
  rcases le_total (ones x (2*j)) u with he|he
  · exact ⟨w,by rw [Nat.sub_eq_zero_of_le he,pow_zero,mul_one]⟩
  refine ⟨w*3^(ones x (2*j)-u),?_⟩
  simp [phase,num_empty he]

end

end Collatz.RealGrid
