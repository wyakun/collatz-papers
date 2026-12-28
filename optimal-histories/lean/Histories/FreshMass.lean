module

public import Histories.Weighted

/-! A surviving old child can use at most two thirds of the total jump of its siblings. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma old_lift (hn : 0 < n) (hx : x ∈ labels (n+1)) (ho : x ∉ fresh n) :
    liftNo n x = 0 :=
  Nat.div_eq_of_lt (lt_of_not_ge fun h => ho ((fresh_iff hn).mpr ⟨hx,h⟩))

lemma unique_old (hn : 0 < n) (hx : x ∈ children n r) (hz : z ∈ children n r)
    (hxo : x ∉ fresh n) (hzo : z ∉ fresh n) : x = z := by
  obtain ⟨hx,hpx⟩ := mem_children.mp hx
  obtain ⟨hz,hpz⟩ := mem_children.mp hz
  exact lift_unique hx hz (hpx.trans hpz.symm)
    ((old_lift hn hx hxo).trans (old_lift hn hz hzo).symm)

lemma second_child (hn : 0 < n) (hx : x ∈ children n r) :
    ∃ y ∈ children n r, y ≠ x ∧ delta n x ≤ 2 * delta n y := by
  by_cases ha : lastGap n x = 1
  · obtain ⟨y,hy,hb,he⟩ := paired_child hn hx (b := 2) (by omega) (by decide)
    rw [weight,weight,ha,hb] at he
    exact ⟨y,hy,by rintro rfl; omega,by linarith only [he]⟩
  have hg := gap_pos (mem_labels.mp (mem_children.mp hx).1).1.1 n
  obtain ⟨y,hy,hb,he⟩ := earlier_child hn hx (b := 1) one_pos (.inl hg)
  rw [weight,weight,hb,pow_one] at he
  have hp : (1:ℝ) ≤ 2^lastGap n x := one_le_pow₀ (by norm_num)
  exact ⟨y,hy,by rintro rfl; omega,(le_mul_of_one_le_left
    (delta_pos (mem_children.mp hx).1).le hp).trans he⟩

lemma child_third (hn : 0 < n) (r : ℕ) :
    ∑ x ∈ children n r, delta n x ≤ 3 * ∑ x ∈ children n r with x ∈ fresh n, delta n x := by
  have hnn : ∀ x ∈ (children n r).filter (fun x => x ∈ fresh n), 0 ≤ delta n x :=
    fun _ hx => (delta_pos (mem_children.mp (mem_filter.mp hx).1).1).le
  rw [← sum_filter_add_sum_filter_not (children n r) (fun x => x ∈ fresh n)]
  rcases ((children n r).filter (fun x => x ∉ fresh n)).eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty]
    linarith only [sum_nonneg hnn]
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hx',ho⟩ := mem_filter.mp hx
  obtain ⟨y,hy,he,h⟩ := second_child hn hx'
  have hf : y ∈ fresh n := by
    by_contra h'
    exact he (unique_old hn hy hx' h' ho)
  have hs := single_le_sum hnn (mem_filter.mpr ⟨hy,hf⟩)
  rw [sum_eq_single_of_mem x hx (fun z hz hne =>
      False.elim (hne (unique_old hn (mem_filter.mp hz).1 hx' (mem_filter.mp hz).2 ho)))]
  linarith only [hs,h]

lemma labels_filter_fresh (n : ℕ) :
    (labels (n+1)).filter (fun x => x ∈ fresh n) = fresh n := by
  ext
  simp [fresh]

theorem fresh_third (hn : 0 < n) :
    ∑ x ∈ labels (n+1), delta n x ≤ 3 * ∑ x ∈ fresh n, delta n x := by
  have hmap : ∀ x ∈ labels (n+1), parent n x ∈ active n := fun _ => parent_active hn
  conv_rhs => rw [← labels_filter_fresh n,sum_filter,← sum_fiberwise_of_maps_to hmap,mul_sum]
  rw [← sum_fiberwise_of_maps_to hmap]
  exact sum_le_sum fun r _ => by simpa only [children,sum_filter] using child_third hn r

end
end Collatz.Histories
