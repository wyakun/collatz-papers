module

public import Histories.Signed
public import Histories.Criteria

/-! The one-endpoint test uses shorter histories only. A short tie is sufficient. It is unnecessary to certify the whole next table. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def Witness (n x k z : ℕ) :=
  k < n ∧ z%2 = 1 ∧ U^[k] z = U^[n] x ∧ cost n x ≤ cost k z
def Vetoed (n x : ℕ) := ∃ k z, Witness n x k z

theorem signed_least (hn : 0 < n) :
    IsLeast {x | Admissible x ∧ 0 < signed n x} (least n) := by
  refine ⟨⟨(least_wins hn).admissible (least_gt hn),(least_wins hn).signed_pos⟩,?_⟩
  rintro x ⟨hx,h⟩
  rcases signed_dominance hx hn h with hw|⟨z,hz,ht,hw,_⟩
  · exact least_actual hx.2.1 hw
  exact (least_actual hz hw).trans (by omega)

theorem signed_peak (hn : 0 < n) :
    IsGreatest {v | ∃ x, Admissible x ∧ signed n x = v} (peak n) := by
  refine ⟨⟨_,(peak_wins hn).admissible (peak_gt hn),(peak_wins hn).signed_eq⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : 0 < signed n x
  · rcases signed_dominance hx hn h with hw|⟨z,hz,_,_,_,ht⟩
    · rw [hw.signed_eq]; exact peak_actual hn hx.2.1
    exact ht.le.trans (peak_actual hn hz)
  exact (not_lt.mp h).trans (peak_pos hn).le

theorem veto_iff (hx : x%2 = 1) (hn : 0 < n) :
    Vetoed n x ↔ signed n x ≤ 0 := by
  rw [signed,sub_nonpos]
  constructor
  · rintro ⟨k,z,hk,hz,he,hc⟩
    rw [← he]
    exact hc.trans (cost_le hz (by omega))
  intro h
  obtain ⟨z,k,hz,hk,he,hc⟩ := value_best (odd_iter hx n) (n-1)
  exact ⟨k,z,by omega,hz,he,h.trans_eq hc.symm⟩

theorem single_endpoint (hn : 0 < n) :
    least n < least (n+1) ↔ Vetoed (n+1) (least n) := by
  rw [veto_iff (least_wins hn).1 (Nat.succ_pos n)]
  constructor
  · intro h
    exact le_of_not_gt fun hp => h.not_ge ((signed_least (Nat.succ_pos n)).2
      ⟨(least_wins hn).admissible (least_gt hn),hp⟩)
  intro h
  refine lt_of_le_of_ne (least_mono hn (Nat.le_succ n)) ?_
  intro e
  rw [e] at h
  exact (least_wins (Nat.succ_pos n)).signed_pos.not_ge h

theorem infinitely_many_vetoes :
    (∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ Vetoed (n+1) (least n)) ↔ CollatzConjecture := by
  rw [← rises_iff]
  constructor
  · intro h N
    obtain ⟨n,hN,hn,he⟩ := h N
    exact ⟨n,hN,hn,(single_endpoint hn).mpr he⟩
  intro h N
  obtain ⟨n,hN,hn,he⟩ := h N
  exact ⟨n,hN,hn,(single_endpoint hn).mp he⟩

theorem every_admissible :
    (∀ x, Admissible x → ∃ n > 0, Vetoed n x) ↔ CollatzConjecture := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨x,hx,hp⟩ := failure_iff.mp hc
    obtain ⟨n,hn,hv⟩ := h x ((hp 1 one_pos).admissible hx)
    exact (hp n hn).signed_pos.not_ge ((veto_iff hp.odd hn).mp hv)
  intro hc x hx
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    ((least_escape hc).eventually (eventually_gt_atTop x))).exists
  exact ⟨n,hn,(veto_iff hx.1 hn).mpr (le_of_not_gt fun hp =>
    h.not_ge ((signed_least hn).2 ⟨hx,hp⟩))⟩

end
end Collatz.Histories
