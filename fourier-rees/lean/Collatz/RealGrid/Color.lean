module

public import Collatz.RealGrid.Coordinates

/-!
# Visibility and the real coordinate along the initial black run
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

lemma Lift.visible (h : Lift u e k x j w) (ht : |raw u e k x j| ≤ j) :
    Visible (grid u e x) k j := by
  have hc := abs_le.mp (h.size.trans ht)
  have hp := abs_le.mp (abs_phase (grid u e x) k j)
  apply visible_of_eq (a:=w) h
  have hh : |(w:ℝ)| ≤ j+1 := by rw [abs_le]; constructor <;> linarith
  exact_mod_cast hh

lemma zero_raw (x : Bits N) (k : ℤ) (u e : ℕ) :
    raw u e k x 0 = initialValue u e k := by
  simp [raw,position]

lemma black_raw (x : Bits N) (hn : 2*(j+1) ≤ N)
    (hx : initialValue u e k ≠ 0)
    (hb : ∀ l ≤ j, ¬White (grid u e x) k l) :
    |raw u e k x j| ≤ δ := by
  have hs := Exchange.short x u e hn
  have he := first_black (hs.valid (by norm_num [Precision.δ]) k)
    (fun l _ => gain _ _ _ l) (Nat.lt_succ_self j) hb
  have hq : ones x (2*j) < u := by
    by_contra! hq
    rw [num_empty hq,mul_zero,BinaryExit.origin] at he
    exact hx (by simp [initialValue,he])
  have hw : Lift u e k x j 0 := by simpa [Lift] using he
  rw [hw.formula,Nat.sub_eq_zero_of_le hq.le,pow_zero,mul_one,Int.cast_zero,add_zero]
  have ht := hb j le_rfl
  simpa [White,whiteAt] using ht

end

end Collatz.RealGrid
