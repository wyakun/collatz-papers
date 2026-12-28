module

public import Histories.Separation
public import Histories.FixedBlock
public import Histories.CutoffCode

/-! Each of the two possible obstructions has its own test. Only the cycle test gives a finite certificate. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}

def ExtraCycle := ∃ y : ℕ, y%2 = 1 ∧ y ≠ 1 ∧ y ∈ periodicPts U
def AnyEscape := ∃ x : ℕ, x%2 = 1 ∧ Escapes x
def Fires (n : ℕ) := ∃ y ∈ active n, y ≠ 1 ∧ Detected n y

def cycleFlag (k : ℕ) (p q : ℕ → ℕ) : Bool :=
  decide (∃ y ∈ visibleRows k p q, y ≠ 1 ∧ certificate (k+1) q y = true)

open Classical

lemma cycleFlag_iff (k : ℕ) : cycleFlag k (row k) (row (k+1)) = true ↔ Fires (k+1) := by
  simp only [cycleFlag,decide_eq_true_eq,visible_eq,Fires]
  exact exists_congr fun y => and_congr_right fun h =>
    and_congr_right fun _ => certificate_iff (mem_rows.mp (mem_active.mp h).1).2 _

lemma fires_sound (h : Fires n) : ExtraCycle := by
  obtain ⟨y,hy,hne,hd⟩ := h
  have ho := (mem_rows.mp (mem_active.mp hy).1).2
  exact ⟨y,ho,hne,detected_sound ho hd⟩

lemma other_periodic {y : ℕ} (hy : y ∈ periodicPts U) (hne : y ≠ 1) :
    ¬ Meets y 1 := by
  have hr : Returns y 0 (minimalPeriod U y) :=
    ⟨minimalPeriod_pos_of_mem_periodicPts hy,isPeriodicPt_minimalPeriod U y⟩
  exact fun h => hne (fixed_return hr h)

theorem fires_eventually (h : ExtraCycle) : ∀ᶠ n in atTop, Fires n := by
  obtain ⟨y,hy,hne,hp⟩ := h
  obtain ⟨z,hm,hz⟩ := has_permanent hy
  have hcyc : Cyclic y := ⟨0,hp⟩
  have hn : z ≠ 1 := fun e => other_periodic hp hne (e ▸ hm)
  filter_upwards [hz.visible,test_correct hz.odd] with n hv ht
  exact ⟨_,(mem_labels'.mp hv).2,mt (endpoint_trivial hz n).mp hn,
    ht.mpr (hcyc.transfer hm)⟩

theorem finite_cycle_detection :
    (∃ k, cycleFlag k (row k) (row (k+1)) = true) ↔ ExtraCycle := by
  constructor
  · rintro ⟨k,h⟩
    exact fires_sound ((cycleFlag_iff k).mp h)
  intro h
  obtain ⟨n,he,hn⟩ := ((fires_eventually h).and (eventually_gt_atTop 0)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨k,(cycleFlag_iff _).mpr he⟩

lemma named_positive (hx : x%2=1) : 0 < named (name x) := by
  rw [named_eq hx]
  exact component_pos hx

lemma named_rep (h : 0 < named x) : Representative x :=
  byContradiction fun he => h.ne' (named_other he)

lemma cycleTerm_nn (x : ℕ) : 0 ≤ cycleTerm x := by unfold cycleTerm; split <;> simp [named_nn]
lemma escapeTerm_nn (x : ℕ) : 0 ≤ escapeTerm x := by unfold escapeTerm; split <;> simp [named_nn]

theorem cycleTotal_pos : 0 < cycleTotal ↔ ExtraCycle := by
  constructor
  · intro h
    by_contra he
    have hz : cycleTerm = fun _ => 0 := by
      funext x
      apply le_antisymm _ (cycleTerm_nn x)
      by_contra! hh
      unfold cycleTerm at hh
      split at hh
      · rename_i h
        obtain ⟨hneq,m,hp⟩ := h
        have hx := named_rep hh
        have hne : U^[m] x ≠ 1 := fun e => hneq (permanent_hits_one
          (show Permanent x from hx.2 ▸ (name_spec hx.1).2) e)
        exact he ⟨_,odd_iter hx.1 m,hne,hp⟩
      exact lt_irrefl _ hh
    simp [cycleTotal,hz] at h
  rintro ⟨y,hy,hne,hp⟩
  have hc : Cyclic y := ⟨0,hp⟩
  have he : name y ≠ 1 := fun e => other_periodic hp hne ((name_spec hy).1.trans
    (by rw [e]; exact Meets.refl _))
  apply lt_of_lt_of_le _ (cycle_summable.le_tsum (name y) (fun _ _ => cycleTerm_nn _))
  rw [cycleTerm,ite_eq_left (And.intro he (hc.transfer (name_spec hy).1))]
  exact named_positive hy

theorem escapeTotal_pos : 0 < escapeTotal ↔ AnyEscape := by
  constructor
  · intro h
    by_contra he
    have hz : escapeTerm = fun _ => 0 := by
      funext x
      apply le_antisymm _ (escapeTerm_nn x)
      by_contra! hh
      unfold escapeTerm at hh
      split at hh
      · exact he ⟨_,(named_rep hh).1,‹Escapes x›⟩
      exact lt_irrefl _ hh
    simp [escapeTotal,hz] at h
  rintro ⟨x,hx,he⟩
  apply lt_of_lt_of_le _ (escape_summable.le_tsum (name x) (fun _ _ => escapeTerm_nn _))
  rw [escapeTerm,ite_eq_left (he.transfer (name_spec hx).1)]
  exact named_positive hx

theorem two_obstructions : ¬CollatzConjecture ↔ ExtraCycle ∨ AnyEscape := by
  rw [← excess_iff,excess,scalar_identity,← cycleTotal_pos,← escapeTotal_pos]
  have h₁ : 0 ≤ cycleTotal := tsum_nonneg cycleTerm_nn
  have h₂ : 0 ≤ escapeTotal := tsum_nonneg escapeTerm_nn
  constructor
  · contrapose!
    rintro ⟨h,h'⟩
    linarith
  rintro (h|h) <;> linarith

end
end Collatz.Histories
