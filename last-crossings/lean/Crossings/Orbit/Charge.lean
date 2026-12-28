module
public import Crossings.Separation
public import Mathlib.Data.Set.Card

/-! Quantitative form of the countability argument, including ties. -/
@[expose] public section
noncomputable section
namespace Crossings.ClassExpansion
open Set Function

variable {T I K : Type*} [LinearOrder T] (E : ClassExpansion T I K)

theorem mask_small (l r a : T) :
    E.mask l r a ⊆ {i | E.coeff l i ≠ E.coeff r i} := fun _ h => h.1

theorem mask_finite (l r a : T) : (E.mask l r a).Finite :=
  (E.scarce l r).subset (E.mask_small l r a)

/-- Totally ordered by the threshold, regardless of ties. -/
theorem same_rank {l r a b : T} (e : (E.mask l r a).ncard = (E.mask l r b).ncard) :
    E.mask l r a = E.mask l r b := by
  by_contra ne
  rcases le_total (E.weight (E.tag a)) (E.weight (E.tag b)) with h|h
  · have sub : E.mask l r a ⊆ E.mask l r b := fun _ g => ⟨g.1,g.2.trans h⟩
    exact e.not_lt (ncard_lt_ncard (ssubset_of_subset_of_ne sub ne) (E.mask_finite _ _ _))
  · have sub : E.mask l r b ⊆ E.mask l r a := fun _ g => ⟨g.1,g.2.trans h⟩
    exact e.symm.not_lt (ncard_lt_ncard (ssubset_of_subset_of_ne sub (Ne.symm ne)) (E.mask_finite _ _ _))

theorem survivor_bound (hs : E.Survives) (l r : T) :
    (Icc l r).ncard ≤ 2 * ({i | E.coeff l i ≠ E.coeff r i}.ncard + 1) := by
  classical
  let n := {i | E.coeff l i ≠ E.coeff r i}.ncard
  let rank := fun a : T => (⟨(E.mask l r a).ncard,Nat.lt_succ_of_le
    (ncard_le_ncard (E.mask_small l r a) (E.scarce l r))⟩ : Fin (n+1))
  let first := fun a => ∃ b, l ≤ b ∧ b < a ∧ E.mask l r b = E.mask l r a
  let key := fun a : T => (decide (first a),rank a)
  have step (a c : T) (ha : l ≤ a) (hc : c ≤ r) (h : a < c)
      (e : key a = key c) : False := by
    have m : E.mask l r a = E.mask l r c :=
      E.same_rank (congrArg Fin.val (congrArg Prod.snd e))
    have f : decide (first a) = decide (first c) := congrArg Prod.fst e
    have g : first c := ⟨a,ha,h,m⟩
    have j : first a := of_decide_eq_true (f.trans (decide_eq_true g))
    obtain ⟨b,hb,hba,mb⟩ := j
    exact E.mask_ne hs hb hba h hc (mb.trans m)
  have inj : Injective (fun a : Icc l r => key a.val) := by
    intro a c e
    rcases lt_trichotomy a.val c.val with h|h|h
    · exact (step a c a.property.1 c.property.2 h e).elim
    · exact Subtype.ext h
    · exact (step c a c.property.1 a.property.2 h e.symm).elim
  have := (E.finite_between hs l r).fintype
  have h := Fintype.card_le_of_injective _ inj
  simpa [n] using h

end Crossings.ClassExpansion
