module

public import Collatz.RealGrid.Color

/-!
# The first white point when the radius keeps divisibility
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

structure Exit {N : ℕ} (x : Bits N) (u e : ℕ) (k : ℤ) (H r t : ℕ) : Prop where
  room : 6*H ≤ N
  budget : t < H
  time : t ≤ r
  twice : r ≤ 2*t
  kept : (4:ℤ)^r ∣ (grid u e x).num k 0
  white : White (grid u e x) k t
  black : ∀ j < t, ¬White (grid u e x) k j
  stop : r < 2*t → ¬Visible (grid u e x) k r

variable {u e N H r t : ℕ} {k : ℤ} {x : Bits N}

lemma first_point (hn : 6*H ≤ N) (hc : cut (grid u e x) k H = r)
    (hr : r < 2*H) (hd : (4:ℤ)^r ∣ (grid u e x).num k 0) :
    ∃ t, Exit x u e k H r t := by
  have hs := signal (grid u e x) k H
  rw [hc] at hs
  obtain ⟨j,hj,hjr,hj',hs'⟩ := hs.resolve_left hr.not_ge
  have h : ∃ t, White (grid u e x) k t := ⟨j,hj'⟩
  let t := Nat.find h
  have ht : t ≤ j := Nat.find_min' h hj'
  have hw : White (grid u e x) k t := Nat.find_spec h
  have hu : r ≤ 2*t := by
    rw [← hc]
    exact cut_le (Or.inr ⟨t,by omega,by omega,hw,Or.inl le_rfl⟩)
  refine ⟨t,hn,by omega,by omega,hu,hd,hw,fun l hl => Nat.find_min h hl,?_⟩
  intro hl
  exact hs'.resolve_left (by omega)

namespace Exit

lemma above (h : Exit x u e k H r t) : δ < |raw u e k x t| := by
  obtain ⟨w,hw⟩ := lift_exists h.kept h.time
  simpa using (hw.away.mpr h.white) 0

lemma nonzero (h : Exit x u e k H r t) : initialValue u e k ≠ 0 := by
  intro he
  have hs := h.above
  simp [raw,he] at hs
  exact (not_lt.mpr Precision.δ_pos.le) hs

lemma below (h : Exit x u e k H r t) {j : ℕ} (hj : j < t) :
    |raw u e k x j| ≤ δ := by
  have h₁ := h.room
  have h₂ := h.budget
  exact black_raw x (by omega) h.nonzero (fun l hl => h.black l (by omega))

end Exit

end

end Collatz.RealGrid
