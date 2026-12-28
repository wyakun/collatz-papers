module

public import Histories.BitCount
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.Finite

/-! Meeting of forward orbits, escape, and the positive period of a component. The value zero is reserved for escape. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def Meets (x z : ℕ) := ∃ n k : ℕ, U^[n] x = U^[k] z
def Escapes (x : ℕ) := Injective fun n : ℕ => U^[n] x
def Returns (x m r : ℕ) := 0 < r ∧ IsPeriodicPt U r (U^[m] x)
def Cyclic (x : ℕ) := ∃ m, U^[m] x ∈ periodicPts U
def period (x : ℕ) := if h : Cyclic x then minimalPeriod U (U^[h.choose] x) else 0

lemma Meets.refl (x : ℕ) : Meets x x := ⟨0,0,rfl⟩

lemma Meets.symm (h : Meets x y) : Meets y x := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,h.symm⟩

lemma extend_meet (h : U^[n] x = U^[k] z) (d : ℕ) :
    U^[n+d] x = U^[k+d] z := by rw [it_add,it_add,h]

lemma Meets.trans (h : Meets x y) (h' : Meets y z) : Meets x z := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,h'⟩ := h'
  exact ⟨a+c,d+b,(extend_meet h c).trans (by rw [Nat.add_comm b]; exact extend_meet h' b)⟩

lemma meets_iter (n x : ℕ) : Meets x (U^[n] x) := ⟨n,0,rfl⟩

lemma Returns.eq (h : Returns x m r) : U^[m+r] x = U^[m] x := by
  rw [it_add]
  exact h.2

lemma Returns.later (h : Returns x m r) (hm : m ≤ n) : Returns x n r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Returns,it_add]
  exact ⟨h.1,h.2.apply_iterate d⟩

lemma return_at {i j : ℕ} (ht : i < j) (he : U^[i] x = U^[j] x) : Returns x i (j-i) := by
  refine ⟨by omega,?_⟩
  change U^[j-i] (U^[i] x) = U^[i] x
  rw [← it_add,Nat.add_sub_of_le ht.le,he]

lemma Returns.cyclic (h : Returns x m r) : Cyclic x := ⟨m,mk_mem_periodicPts h.1 h.2⟩

lemma Returns.not_escape (h : Returns x m r) : ¬ Escapes x := by
  intro he
  have h₁ : m+r = m := he h.eq
  have := h.1
  omega

theorem not_escape_iff : ¬ Escapes x ↔ Cyclic x := by
  constructor
  · contrapose
    intro hn i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (hn (return_at h he).cyclic).elim
    · exact h
    exact (hn (return_at h he.symm).cyclic).elim
  rintro ⟨m,h⟩
  obtain ⟨r,hr,hp⟩ := mem_periodicPts.mp h
  exact Returns.not_escape (r := r) (m := m) ⟨hr,hp⟩

lemma Cyclic.transfer (hc : Cyclic x) (hm : Meets x z) : Cyclic z := by
  obtain ⟨m,h⟩ := hc
  obtain ⟨r,hr,hp⟩ := mem_periodicPts.mp h
  obtain ⟨n,k,he⟩ := hm
  have h' := (Returns.later (x := x) (m := m) (r := r) ⟨hr,hp⟩ (Nat.le_add_left m n)).2
  rw [extend_meet he m] at h'
  exact ⟨_,mk_mem_periodicPts hr h'⟩

lemma Escapes.transfer (he : Escapes x) (hm : Meets x z) : Escapes z := by
  by_contra h
  exact not_escape_iff.mpr ((not_escape_iff.mp h).transfer hm.symm) he

lemma Escapes.simple (he : Escapes x) (n : ℕ) : Simple n x := fun _ _ _ _ h => he h

lemma Escapes.phase (hx : Escapes x) (h : U^[n] x = U^[k] z) (h' : U^[a] x = U^[b] z) :
    n+b = a+k := by
  apply hx
  exact (extend_meet h b).trans (by rw [Nat.add_comm k]; exact (extend_meet h' k).symm)

theorem Escapes.leaves (hx : Escapes x) : Tendsto (fun n => U^[n] x) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have h : ∀ᶠ n : ℕ in atTop, ∀ z ∈ range b, U^[n] x ≠ z := by
    apply (eventually_all_finset _).mpr
    intro z _
    by_cases e : ∃ m : ℕ, U^[m] x = z
    · obtain ⟨m,rfl⟩ := e
      filter_upwards [eventually_gt_atTop m] with n hn using fun he => hn.ne' (hx he)
    exact Eventually.of_forall fun n he => e ⟨n,he⟩
  filter_upwards [h] with n hn
  exact le_of_not_gt fun h' => hn _ (mem_range.mpr h') rfl

lemma period_at (h : U^[m] x ∈ periodicPts U) :
    period x = minimalPeriod U (U^[m] x) := by
  have hc : Cyclic x := ⟨m,h⟩
  rw [period,dite_eq_left hc,← minimalPeriod_apply_iterate hc.choose_spec m,
    ← minimalPeriod_apply_iterate h hc.choose,← it_add,← it_add,Nat.add_comm]

lemma period_pos (hc : Cyclic x) : 0 < period x := by
  rw [period_at hc.choose_spec]
  exact minimalPeriod_pos_of_mem_periodicPts hc.choose_spec

lemma period_zero (he : Escapes x) : period x = 0 := by
  have h : ¬ Cyclic x := fun h => not_escape_iff.mpr h he
  exact dite_eq_right h

lemma Returns.minimal (h : Returns x m r) : Returns x m (period x) ∧ period x ≤ r := by
  rw [period_at (mk_mem_periodicPts h.1 h.2)]
  exact ⟨⟨h.2.minimalPeriod_pos h.1,isPeriodicPt_minimalPeriod _ _⟩,h.2.minimalPeriod_le h.1⟩

lemma Cyclic.returns (hc : Cyclic x) : ∃ m, Returns x m (period x) := by
  obtain ⟨m,h⟩ := hc
  rw [period_at h]
  exact ⟨m,minimalPeriod_pos_of_mem_periodicPts h,isPeriodicPt_minimalPeriod _ _⟩

theorem Meets.period_eq (hm : Meets x z) : period x = period z := by
  by_cases he : Escapes x
  · rw [period_zero he,period_zero (he.transfer hm)]
  obtain ⟨m,h⟩ := (not_escape_iff.mp he).returns
  obtain ⟨n,k,e⟩ := hm
  have hp := (h.later (Nat.le_add_left m n)).2
  rw [period_at (mk_mem_periodicPts h.1 hp),extend_meet e m]
  rw [extend_meet e m] at hp
  exact (period_at (mk_mem_periodicPts h.1 hp)).symm

end
end Collatz.Histories
