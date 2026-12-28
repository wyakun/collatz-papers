module

public import Histories.Sparse

/-! A finite level-set comparison and the sharp sparse bound with dyadic correction. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma sum_layers (S : Finset ℕ) (w f : ℕ → ℝ) (hw : ∀ x ∈ S, 0 < w x)
    (h : ∀ c : ℝ, 0 ≤ c → ∑ x ∈ S with c < w x, f x ≤ 0) :
    ∑ x ∈ S, f x * w x ≤ 0 := by
  let L := fun c => S.filter fun x => c < w x
  suffices aux : ∀ d : ℕ, ∀ c : ℝ, 0 ≤ c → (L c).card ≤ d →
      ∑ x ∈ L c, f x*(w x-c) ≤ 0 by
    have he : L 0 = S := Finset.filter_true_of_mem hw
    simpa only [he,sub_zero] using aux _ 0 le_rfl le_rfl
  intro d
  induction d with
  | zero =>
    intro c _ hd
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hd),sum_empty]
  | succ d ih =>
    intro c hc hd
    rcases (L c).eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty]
    obtain ⟨x,hx,hmin⟩ := exists_min_image (L c) w hne
    have hlt : c < w x := (mem_filter.mp hx).2
    have hs : L (w x) ⊂ L c := by
      refine ⟨fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
        hlt.trans (mem_filter.mp hy).2⟩,fun h' => ?_⟩
      exact (lt_irrefl _) (mem_filter.mp (h' hx)).2
    have hh := card_lt_card hs
    have hsum : ∑ y ∈ L (w x), f y*(w y-w x) = ∑ y ∈ L c, f y*(w y-w x) := by
      apply sum_subset hs.1
      intro y hy hnot
      have ht : w y ≤ w x := le_of_not_gt fun hl => hnot (mem_filter.mpr
        ⟨(mem_filter.mp hy).1,hl⟩)
      rw [le_antisymm ht (hmin y hy),sub_self,mul_zero]
    have hi := ih (w x) (hc.trans hlt.le) (by omega)
    rw [hsum] at hi
    have hi' : (∑ y ∈ L c, f y) * (w x-c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (h c hc) (sub_nonneg.mpr hlt.le)
    rw [sum_mul] at hi'
    apply le_trans _ (add_nonpos hi hi')
    rw [← sum_add_distrib]
    exact sum_le_sum fun y _ => le_of_eq (by ring)

lemma dyadic_sum (k : ℕ) :
    ∑ j ∈ range k, (1:ℝ)/2^(j+1) = 1-1/2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

lemma sparse_sharp (hn : 0 < n) {S : Finset ℕ}
    (hp : ∀ x ∈ S, x ∈ fresh n ∧ parent n x = y) :
    ∑ x ∈ S, (1:ℝ)/liftNo n x ≤ 227/100 * (1-1/2^S.card) := by
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  have h := harmonic_sharp (S.card-1)
  rw [Nat.sub_add_cancel (card_pos.mpr hne)] at h
  exact (sparse_harmonic hn hp).trans h

end
end Collatz.Histories
