module

public import Histories.Siblings

/-! The sequence in Lemma 2.4, with zeros at all missing exponents. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def weightAt (n r a : ℕ) : ℝ :=
  ∑ x ∈ children n r with lastGap n x = a, weight n x

lemma weightAt_child (hx : x ∈ children n r) (ha : lastGap n x = a) :
    weightAt n r a = weight n x := by
  apply sum_eq_single_of_mem x (mem_filter.mpr ⟨hx,ha⟩)
  intro z hz hne
  obtain ⟨hz,hg⟩ := mem_filter.mp hz
  exact (hne (child_unique (mem_children.mp hz).1 (mem_children.mp hx).1
    ((mem_children.mp hz).2.trans (mem_children.mp hx).2.symm) (hg.trans ha.symm))).elim

lemma weightAt_nn (n r a : ℕ) : 0 ≤ weightAt n r a :=
  sum_nonneg fun _ hx => (weight_pos (mem_children.mp (mem_filter.mp hx).1).1).le

lemma weightAt_either (n r a : ℕ) :
    weightAt n r a = 0 ∨ ∃ x ∈ children n r, lastGap n x = a := by
  by_cases h : ∃ x ∈ children n r, lastGap n x = a
  · exact .inr h
  left
  apply sum_eq_zero
  intro x hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  exact (h ⟨x,hx,ha⟩).elim

theorem weightAt_compare (hn : 0 < n) (hb : 0 < b)
    (hl : b ≤ a ∨ b = a+1 ∧ b%2=0) (r : ℕ) :
    weightAt n r a ≤ weightAt n r b := by
  rcases weightAt_either n r a with he|⟨x,hx,ha⟩
  · rw [he]; exact weightAt_nn _ _ _
  obtain ⟨y,hy,he,h⟩ := earlier_child hn hx hb (by rwa [ha])
  rw [weightAt_child hx ha,weightAt_child hy he]
  exact h

theorem weightAt_pairs (hn : 0 < n) (r k : ℕ) :
    weightAt n r (2*k+1) = weightAt n r (2*k+2) := by
  exact le_antisymm (weightAt_compare hn (by omega) (by omega) _)
    (weightAt_compare hn (by omega) (by omega) _)

theorem weightAt_bound (hn : 0 < n) (hr : r ∈ rows n) (a : ℕ) :
    weightAt n r a ≤ 3*jump n r := by
  rcases weightAt_either n r a with he|⟨x,hx,ha⟩
  · rw [he]; exact mul_nonneg (by norm_num) (jump_nn (mem_rows.mp hr).2 _)
  have h := jump_child hn (mem_labels.mp (mem_children.mp hx).1).1
  rw [(mem_children.mp hx).2,scale] at h
  rw [weightAt_child hx ha,weight,delta,mul_comm,← le_div_iff₀ (by positivity)]
  simpa only [div_mul_eq_mul_div] using h

end
end Collatz.Histories
