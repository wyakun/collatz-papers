module

public import Collatz.RealGrid.Point

/-!
# The grid numerator after dividing out a binary power
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N j r : ℕ} {k w : ℤ} {x : Bits N}

def Lift (u e : ℕ) (k : ℤ) (x : Bits N) (j : ℕ) (w : ℤ) :=
  (grid u e x).num k 0 = 4^j * ((grid u e x).num k j + (grid u e x).A j*w)

lemma lift_exists (h : (4:ℤ)^r ∣ (grid u e x).num k 0) (hj : j ≤ r) :
    ∃ w, Lift u e k x j w := by
  obtain ⟨q,hq⟩ := dvd_trans (pow_dvd_pow 4 hj) h
  have hm := BinaryExit.merge (grid u e x) (fun i => gain _ _ _ i) k j
  rw [hq] at hm
  have ha : (grid u e x).A j = (3:ℤ)^(u-ones x (2*j)) := rfl
  rw [ha] at hm
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp (BinaryExit.cancel_four hm).symm
  refine ⟨w,?_⟩
  rw [Lift,hq,ha,← hw,add_sub_cancel]

lemma num_empty (h : u ≤ ones x (2*j)) (e : ℕ) (k : ℤ) :
    (grid u e x).num k j = 0 := by
  have he : (grid u e x).A j = 1 := by
    change (3:ℤ)^(u-ones x (2*j)) = 1
    rw [Nat.sub_eq_zero_of_le h,pow_zero]
  simp [Grid.num,he,numerator,Collatz.Subspace.centered]

lemma power_balance (u q : ℕ) :
    (3:ℝ)^(u-q)*3^q = 3^u*3^(q-u) := by
  rw [← pow_add,← pow_add,show u-q+q = u+(q-u) by omega]

end

end Collatz.RealGrid
