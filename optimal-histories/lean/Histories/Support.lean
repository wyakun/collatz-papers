module

public import Histories.Groups

/-! Pointwise stabilization of the support of the observed array.
A group is indexed by an actual displayed label. Its name can no longer
appear after that label has disappeared. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}


lemma seen_leader (hx : x ∈ labels n) :
    (seen n x).1 ∈ labels n ∧ seen n (seen n x).1 = seen n x := by
  have hn : (group n x).Nonempty := ⟨x,group_self hx⟩
  have hs : (seen n x).1 ∈ group n x := by
    change minOrZero (group n x) ∈ group n x
    rw [minOrZero,dite_eq_left hn]
    exact min'_mem _ _
  have hg := connected hs
  refine ⟨(mem_filter.mp hs).1,?_⟩
  generalize (seen n x).1 = y at hg ⊢
  simp only [seen,lengths,hg]

theorem observed_pos_iff (n : ℕ) (p : ℕ × ℕ) :
    0 < observed n p ↔ p.1 ∈ labels n ∧ seen n p.1 = p := by
  constructor
  · intro hh
    by_contra hf
    have h : observed n p = 0 := by
      apply sum_eq_zero
      intro z hz
      have hn : p ≠ seen n z := by
        rintro rfl
        exact hf (seen_leader hz)
      exact ite_eq_right hn
    exact hh.ne' h
  rintro ⟨hz,he⟩
  apply sum_pos' (fun x _ => put_nn (score_nn n x) (seen n x) p)
  exact ⟨_,hz,by rw [put,ite_eq_left he.symm]; exact score_pos.mpr (mem_labels.mp hz).1⟩

theorem array_pos_iff (p : ℕ × ℕ) :
    0 < limitArray p ↔ Permanent p.1 ∧ tag p.1 = p := by
  constructor
  · intro hh
    by_cases h : ∃ x, x%2=1 ∧ tag x = p
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨(name_spec hx).2,tag_name hx⟩
    exact (hh.ne' (array_other h)).elim
  rintro ⟨hp,ht⟩
  have hu := array_at hp.odd
  rw [ht] at hu
  exact (component_pos hp.odd).trans_eq hu.symm

theorem support_stable (p : ℕ × ℕ) :
    ∀ᶠ n : ℕ in atTop, (0 < observed n p ↔ 0 < limitArray p) := by
  by_cases h : Permanent p.1
  · filter_upwards [h.visible,seen_eventual _ h] with n hn he
    rw [observed_pos_iff,array_pos_iff,he,and_iff_right h,and_iff_right hn]
  filter_upwards [eventually_dead h] with n hd
  have hh : p.1 ∉ labels n := fun hz => hd (mem_labels.mp hz).1
  simp [observed_pos_iff,array_pos_iff,h,hh]

theorem absent_stable {p : ℕ × ℕ} (hp : limitArray p = 0) :
    ∀ᶠ n : ℕ in atTop, observed n p = 0 := by
  filter_upwards [support_stable p] with n h
  exact le_antisymm (le_of_not_gt fun hf => (h.mp hf).ne' hp)
    (sum_nonneg fun z _ => put_nn (score_nn n z) (seen n z) p)

end
end Collatz.Histories
