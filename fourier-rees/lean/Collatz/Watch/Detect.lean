module

public import Collatz.Watch.First

/-!
# The end of the real part of one observation
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- After seeing a white point, stop the main part at doubled
elapsed time, or earlier if the real lift loses its short description.
Use twice the requested horizon as the code for an unfinished piece. -/
def Signals (g : Grid) (k : ℤ) (H r : ℕ) : Prop :=
  2*H ≤ r ∨ ∃ i < H, i ≤ r ∧ White g k i ∧ (2*i ≤ r ∨ ¬Visible g k r)

lemma signals_exist (g : Grid) (k : ℤ) (H : ℕ) : ∃ r, Signals g k H r :=
  ⟨2*H,Or.inl le_rfl⟩

def cut (g : Grid) (k : ℤ) (H : ℕ) := Nat.find (signals_exist g k H)

variable {g : Grid} {k : ℤ} {H r : ℕ}

lemma signal (g : Grid) (k : ℤ) (H : ℕ) : Signals g k H (cut g k H) :=
  Nat.find_spec _

lemma no_signal (hr : r < cut g k H) : ¬Signals g k H r :=
  Nat.find_min (signals_exist g k H) hr

lemma cut_le (hs : Signals g k H r) : cut g k H ≤ r := Nat.find_min' _ hs

lemma cut_bound (g : Grid) (k : ℤ) (H : ℕ) : cut g k H ≤ 2*H := cut_le (Or.inl le_rfl)

lemma unfinished (h : 2*H ≤ cut g k H) : ∀ i < H, whiteAt g δ k i = false := by
  intro i hi
  have hh : ¬ White g k i := fun hw =>
    no_signal (show 2*i < cut g k H by omega) (Or.inr ⟨i,hi,by omega,hw,Or.inl le_rfl⟩)
  simpa [White] using hh

theorem complete (h : cut g k H < 2*H) :
    ∃ i < H, i ≤ cut g k H ∧ White g k i ∧ cut g k H ≤ 2*i := by
  obtain ⟨i,hi,hr,hw,_⟩ := (signal g k H).resolve_left h.not_ge
  exact ⟨i,hi,hr,hw,cut_le (Or.inr ⟨i,hi,by omega,hw,Or.inl le_rfl⟩)⟩

theorem before {n : ℕ} (hv : Valid n (whiteAt g δ k) (g.carry k))
    (hg : ∀ j < n, g.gain j = 4) (hn : 2*H ≤ n) (hr : r < cut g k H)
    (hc : cut g k H < 2*H) : Visible g k r := by
  obtain ⟨i,hi,_,hwhite,_⟩ := complete hc
  by_cases hw : ∃ j < H, j ≤ r ∧ White g k j
  · obtain ⟨j,hj,hj',hw⟩ := hw
    by_contra h
    exact no_signal hr (Or.inr ⟨j,hj,hj',hw,Or.inr h⟩)
  have hri : r < i := by
    by_contra! h
    exact hw ⟨i,hi,h,hwhite⟩
  exact visible_black hv hg (by omega) (fun j hj hw' => hw ⟨j,by omega,hj,hw'⟩)

end

end Collatz.Watch
