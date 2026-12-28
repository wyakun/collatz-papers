module

public import Weights.New

/-! The other side of the same-level comparison. An old child has a new sibling with at least its advantage and at most one extra bit. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Histories

variable {n r x : ℕ} {s c : ℝ}

lemma new_lower (hx : x ∈ selected n c) (hc : 0 < c) :
    c/2 * (1/(2:ℝ)^dur n x) ≤ score n x := by
  obtain ⟨hl,hm⟩ := mem_selected.mp hx
  obtain ⟨hw,hx⟩ := displayed_iff.mp hl
  have hb := (margin_bounds hw).2
  have ha : (x:ℝ)+1 ≤ 2^(dur n x+1) := by exact_mod_cast hx
  have ht := real_pos hw.1
  have hp := hc.trans_le hm
  rw [record_score]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [show 1-(1+margin n x/x)⁻¹ = margin n x/(x+margin n x) by field_simp; ring,
    show c/2*(1/2^dur n x) = c/2^(dur n x+1) by rw [pow_succ]; ring]
  exact div_le_div₀ hp.le hm (by positivity) (by linarith)

lemma chosen_charge (hx : x ∈ selected n c) (hc : 0 < c) (hs : 0 < s) :
    (c/2)^s * price s^dur n x ≤ score n x ^ s := by
  have h := new_lower hx hc
  rw [← clock_price, rpow_neg (by positivity),← inv_rpow (by positivity),← one_div,← mul_rpow
    (by positivity) (by positivity)]
  exact rpow_le_rpow (by positivity) h hs.le

theorem group_compare (hn : 0 < n) (hs : 0 < s) (r : ℕ) (c : ℝ) :
    let T := (selected (n+1) c).filter (fun x => parent n x = r)
    price s * (∑ x ∈ T, price s ^ dur (n+1) x) ≤
      (1+price s)*(∑ x ∈ T with x ∈ fresh n, price s ^ dur (n+1) x) := by
  intro T
  let f := fun x => price s ^ dur (n+1) x
  have hp := price_pos s
  have hnn : ∀ x, 0 ≤ f x := fun _ => pow_nonneg hp.le _
  have hch : ∀ x ∈ T, x ∈ children n r := fun x hx =>
    mem_children.mpr ⟨(mem_selected.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  rw [← sum_filter_add_sum_filter_not T (fun x => x ∈ fresh n),mul_add,add_mul,one_mul,add_comm]
  apply add_le_add_left
  rcases (T.filter (fun x => x ∉ fresh n)).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,sum_empty,mul_zero]
    exact sum_nonneg fun y _ => hnn y
  obtain ⟨ht,ho⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hf,hd,hm⟩ := neighbour hn (hch x ht) ho
  have hy' : y ∈ T := mem_filter.mpr ⟨mem_selected.mpr ⟨(mem_children.mp hy).1,
    (mem_selected.mp (mem_filter.mp ht).1).2.trans hm⟩,(mem_children.mp hy).2⟩
  rw [sum_eq_single_of_mem x hx (fun z hz hne =>
    (hne (unique_old hn (hch z (mem_filter.mp hz).1) (hch x ht)
      (mem_filter.mp hz).2 ho)).elim),← pow_succ']
  exact (pow_le_pow_of_le_one hp.le (price_lt hs).le hd).trans
    (single_le_sum (f := f) (fun y _ => hnn y) (mem_filter.mpr ⟨hy',hf⟩))

theorem fresh_price (hn : 0 < n) (hs : 0 < s) (c : ℝ) :
    price s * Z s c (n+1) ≤ (1+price s)*
      (∑ x ∈ selected (n+1) c with x ∈ fresh n, price s ^ dur (n+1) x) := by
  have hall : ∀ x ∈ selected (n+1) c, parent n x ∈ Histories.active n :=
    fun _ hx => parent_active hn (mem_selected.mp hx).1
  rw [Z,sum_filter,← sum_fiberwise_of_maps_to hall,← sum_fiberwise_of_maps_to hall,
    mul_sum,mul_sum]
  apply sum_le_sum
  intro r _
  simpa only [sum_filter] using group_compare hn hs r c

theorem admitted_lower (hn : 0 < n) (hs : 0 < s) (hc : 0 < c) :
    ((c/2)^s * price s / (1+price s)) * Z s c (n+1) ≤ admitted s (n+1) := by
  have ht := price_pos s
  have h₁ := mul_le_mul_of_nonneg_left (fresh_price hn hs c)
    (show 0 ≤ (c/2)^s by positivity)
  let T := (selected (n+1) c).filter fun x => x ∈ fresh n
  have h₂ : T ⊆ fresh n := fun _ hx => (mem_filter.mp hx).2
  rw [admitted,Nat.add_sub_cancel]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₂
    (fun y _ _ => rpow_nonneg (score_nn _ y) s))
  refine le_trans ?_ (sum_le_sum (s := T)
    fun x hx => chosen_charge (mem_filter.mp hx).1 hc hs)
  rw [← mul_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold T
  linarith only [h₁]

theorem admitted_upper (hs : 0 < s) (n : ℕ) : admitted s n ≤ inverse s n := by
  apply sum_le_sum
  intro x _
  have hb := (score_le n x).trans (toll_le x)
  rw [rpow_neg (by positivity),← inv_rpow (by positivity)]
  apply rpow_le_rpow (score_nn _ _) _ hs.le
  by_cases hx : x=0
  · simpa [hx] using hb
  rw [← one_div]
  exact hb.trans (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) x]))

end
end Collatz.Weights
