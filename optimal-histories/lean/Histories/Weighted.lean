module

public import Histories.Siblings
public import Histories.Layers

/-! Initial segments of last exponents and comparison of two measures on the set of children. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def liftCost (n x : ℕ) : ℝ := if x ∈ fresh n then 1/(liftNo n x:ℝ) else 0

lemma initial_dyadic (hn : 0 < n) {S : Finset ℕ} {c : ℝ}
    (hs : S = (children n r).filter fun x => c < weight n x) :
    ∑ x ∈ S, (1:ℝ)/2^lastGap n x = 1-1/2^S.card := by
  let f := fun x => lastGap n x - 1
  have hmem : ∀ x ∈ S, x ∈ children n r ∧ c < weight n x :=
    fun _ hx => mem_filter.mp (hs ▸ hx)
  have hpos : ∀ x ∈ S, 0 < lastGap n x :=
    fun _ hx => gap_pos (mem_labels.mp (mem_children.mp (hmem _ hx).1).1).1.1 n
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy he
    obtain ⟨hx',hpx⟩ := mem_children.mp (hmem x hx).1
    obtain ⟨hy',hpy⟩ := mem_children.mp (hmem y hy).1
    apply child_unique hx' hy' (hpx.trans hpy.symm)
    have := hpos x hx
    have := hpos y hy
    unfold f at he
    omega
  have he : range S.card = S.image f := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn hi,card_range])
    intro j hj
    have h : ∃ x ∈ S, j ≤ f x := by
      by_contra! h
      have : S.card ≤ (range j).card :=
        card_le_card_of_injOn f (fun _ hx => mem_range.mpr (h _ hx)) hi
      rw [card_range] at this
      exact (mem_range.mp hj).not_ge this
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨hx'',hc⟩ := hmem x hx
    unfold f at hx'
    have := hpos x hx
    obtain ⟨y,hy,ha,hw⟩ := earlier_child hn hx'' (Nat.succ_pos j) (.inl (by omega))
    refine mem_image.mpr ⟨y,?_,by simp [f,ha]⟩
    rw [hs]
    exact mem_filter.mpr ⟨hy,hc.trans_le hw⟩
  rw [← dyadic_sum,he,sum_image hi]
  exact sum_congr rfl fun x hx => by rw [show f x+1 = lastGap n x from
    Nat.sub_add_cancel (hpos _ hx)]

lemma liftCost_bound (hn : 0 < n) {S : Finset ℕ} (hs : S ⊆ children n r) :
    ∑ x ∈ S, liftCost n x ≤ 227/100 * (1-1/2^S.card) := by
  simp only [liftCost,← sum_filter]
  refine le_trans (sparse_sharp (y := r) hn ?_) ?_
  · intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    exact ⟨hf,(mem_children.mp (hs hx)).2⟩
  · have h : (S.filter fun x => x ∈ fresh n).card ≤ S.card :=
      card_le_card (filter_subset _ _)
    gcongr
    norm_num

theorem weighted_bound (hn : 0 < n) (r : ℕ) :
    ∑ x ∈ children n r, liftCost n x * weight n x ≤
      227/100 * ∑ x ∈ children n r, delta n x := by
  have h := sum_layers (children n r) (weight n)
    (fun x => liftCost n x - 227/100 * (1/2^lastGap n x))
    (fun _ hx => weight_pos (mem_children.mp hx).1) (by
      intro c _
      rw [sum_sub_distrib,← mul_sum,initial_dyadic (r := r) hn rfl,sub_nonpos]
      exact liftCost_bound hn (filter_subset _ _))
  simp only [sub_mul,mul_assoc,sum_sub_distrib,sub_nonpos] at h
  apply le_trans h
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [weight]
  exact le_of_eq (by field_simp)

end
end Collatz.Histories
