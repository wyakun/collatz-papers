module

public import Histories.Groups
public import Histories.Conjecture

/-! The fixed block is a singleton at every depth. Other blocks from the basin of one are unresolved until their labels disappear. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma label_hit (hx : x ∈ labels n) (ha : a ≤ n) (he : U^[a] x = 1) : x = 1 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  exact only_one (mem_labels.mp hx).1 (by rw [it_add,he,fixed])

lemma same_fixed (h : z ∈ group n x) : z = 1 ↔ x = 1 := by
  have he := (mem_filter.mp h).2
  clear h
  induction he with
  | refl => rfl
  | @tail y z _ h ih =>
    obtain ⟨hy,hz,a,ha,b,hb,h⟩ := h
    refine Iff.trans ?_ ih
    exact ⟨fun he => label_hit hy ha (by rw [h,he,fixed]),
      fun he => label_hit hz hb (by rw [← h,he,fixed])⟩

theorem singleton_one (hn : 0 < n) : group n 1 = {1} := by
  ext z
  rw [mem_singleton]
  exact ⟨fun h => (same_fixed h).mpr rfl,fun h => h.symm ▸ group_self (label_one hn)⟩

theorem seen_one (hn : 0 < n) : seen n 1 = (1,1) := by
  rw [seen]
  refine Prod.ext (minOrZero_eq (group_self (label_one hn))
    fun z hz => ((same_fixed hz).mpr rfl).ge) ?_
  have h : 1 ∈ lengths n 1 := mem_filter.mpr
    ⟨mem_range.mpr (by omega),1,group_self (label_one hn),0,hn,one_pos,U_one⟩
  exact minOrZero_eq h fun r hr => period_one ▸ (observed_length hr).2.1

lemma fixed_return (hr : Returns z a r) (hm : Meets z 1) : U^[a] z = 1 := by
  obtain ⟨k,hk⟩ := hm.one
  have hu := (hr.minimal.1).2
  rw [hm.period_eq,period_one] at hu
  have hh : U^[k] (U^[a] z) = U^[a] z := iterate_fixed (show U (U^[a] z) = U^[a] z from hu) k
  rw [← it_add,Nat.add_comm,it_add,hk,fixed] at hh
  exact hh.symm

theorem unresolved (hx : x ≠ 1) (hm : Meets x 1) : lengths n x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro r h
  obtain ⟨_,z,hz,a,ha,hr⟩ := mem_filter.mp h
  have he := fixed_return hr ((group_safe hz).symm.trans hm)
  exact hx ((same_fixed hz).mp (label_hit (mem_filter.mp hz).1 (by omega) he))

theorem observed_one (hn : 0 < n) : observed n (1,1) = log (4/3) := by
  have h := label_one hn
  rw [observed,sum_eq_single_of_mem 1 h]
  · rw [put,seen_one hn,ite_eq_left rfl,← mass_eq h,mass_one hn]
  intro z hz hne
  apply ite_eq_right
  intro he
  have hmin : minOrZero (group n z) = 1 := congrArg Prod.fst he.symm
  have hp : (group n z).Nonempty := ⟨_,group_self hz⟩
  rw [minOrZero,dite_eq_left hp] at hmin
  have := min'_mem _ hp
  rw [hmin] at this
  exact hne ((same_fixed this).mp rfl)

end
end Collatz.Histories
