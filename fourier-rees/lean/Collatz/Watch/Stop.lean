module

public import Collatz.Watch.Detect

/-!
# Detection from a fixed prefix
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

structure Agree (g g' : Grid) (k k' : ℤ) (r : ℕ) : Prop where
  moduli : ∀ i ≤ r, g.A i = g'.A i
  points : ∀ i ≤ r, g.num k i = g'.num k' i

variable {g g' : Grid} {k k' : ℤ} {r i H : ℕ}

lemma Agree.white (h : Agree g g' k k' r) (hi : i ≤ r) :
    whiteAt g δ k i = whiteAt g' δ k' i := by
  apply Bool.eq_iff_iff.mpr
  unfold whiteAt
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [phase,h.moduli i hi,h.points i hi]

lemma Agree.visible (h : Agree g g' k k' r) (hi : i ≤ r) :
    Visible g k i ↔ Visible g' k' i := by
  simp only [Visible,lift,h.moduli i hi,h.points i hi,h.points 0 (Nat.zero_le r)]

lemma Agree.signals (h : Agree g g' k k' r) (hi : i ≤ r) :
    Signals g k H i ↔ Signals g' k' H i := by
  unfold Signals White
  rw [h.visible hi]
  apply or_congr_right
  constructor <;> rintro ⟨j,hj,hji,hw,hr⟩ <;> refine ⟨j,hj,hji,?_,hr⟩
  · rwa [← h.white (hji.trans hi)]
  rwa [h.white (hji.trans hi)]

lemma Agree.at_cut (h : Agree g g' k k' r) :
    cut g k H = r ↔ cut g' k' H = r := by
  constructor
  · intro he
    apply le_antisymm (cut_le ((h.signals le_rfl).mp (he ▸ signal g k H)))
    by_contra! hr
    exact no_signal (hr.trans_eq he.symm) ((h.signals hr.le).mpr (signal g' k' H))
  intro he
  apply le_antisymm (cut_le ((h.signals le_rfl).mpr (he ▸ signal g' k' H)))
  by_contra! hr
  exact no_signal (hr.trans_eq he.symm) ((h.signals hr.le).mp (signal g k H))

end

end Collatz.Watch
