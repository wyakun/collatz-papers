module
public import Crossings.Separation
public import Mathlib.Data.Set.Card

/-! The numerical bound for one class in §4.3, including equal weights. -/
@[expose] public section
namespace Crossings
namespace ClassExpansion
open Set
variable {T I K : Type*} [LinearOrder T] (E : ClassExpansion T I K)

/-- Rank of the cut in the support, followed by one bit distinguishing
the two possible levels of each rank. There is no strictness assumption
on weights, even between different slope tags. -/
theorem ncard_between (hs : E.Survives) (l r : T) :
    (Icc l r).ncard ≤ 2 * ({i | E.coeff l i ≠ E.coeff r i}.ncard + 1) := by
  classical
  let S := {i | E.coeff l i ≠ E.coeff r i}
  let rank := fun a => (E.mask l r a).ncard
  have sub (a : T) : E.mask l r a ⊆ S := fun _ h => h.1
  have mono {a b : T} (le : E.weight (E.tag a) ≤ E.weight (E.tag b)) :
      E.mask l r a ⊆ E.mask l r b := fun _ h => ⟨h.1,h.2.trans le⟩
  have tie {a c : T} (e : rank a = rank c) : E.mask l r a = E.mask l r c := by
    rcases le_total (E.weight (E.tag a)) (E.weight (E.tag c)) with h|h
    · exact eq_of_subset_of_ncard_le (mono h) e.ge ((E.scarce l r).subset (sub c))
    · exact (eq_of_subset_of_ncard_le (mono h) e.le ((E.scarce l r).subset (sub a))).symm
  let prev := fun a => ∃ b, l ≤ b ∧ b < a ∧ rank b = rank a
  let code := fun a => 2 * rank a + if prev a then 1 else 0
  have step (a c : T) (ha : l ≤ a) (hc : c ≤ r) (h : a < c)
      (e : code a = code c) : False := by
    have he : rank a = rank c := by unfold code at e; split_ifs at e <;> omega
    have last : prev c := ⟨a,ha,h,he⟩
    have old : prev a := by
      by_contra nh
      simp [code, last, nh, he] at e
    obtain ⟨b,hb,hba,eb⟩ := old
    exact E.mask_ne hs hb hba h hc (tie (eb.trans he))
  have inj : InjOn code (Icc l r) := by
    intro a ha c hc e
    rcases lt_trichotomy a c with h|h|h
    · exact (step a c ha.1 hc.2 h e).elim
    · exact h
    · exact (step c a hc.1 ha.2 h e.symm).elim
  have mem : ∀ a ∈ Icc l r, code a ∈ (↑(Finset.range (2*(S.ncard+1))) : Set ℕ) := by
    intro a _
    have u : rank a ≤ S.ncard := ncard_le_ncard (sub a) (E.scarce l r)
    rw [Finset.mem_coe, Finset.mem_range]
    unfold code
    split <;> omega
  simpa only [ncard_coe_finset, Finset.card_range, S] using ncard_le_ncard_of_injOn code mem inj

end ClassExpansion
end Crossings
