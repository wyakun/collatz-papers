module

public import Weights.Children

/-! A comparison at every positive exponent. The upper estimate uses the number of small lift indices. Both bounds refer to the same level. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Histories
variable {n x y z r : ℕ} {s c : ℝ}

def Z (s c : ℝ) (n : ℕ) := ∑ x ∈ selected n c, price s ^ dur n x
def inverse (s : ℝ) (n : ℕ) := ∑ x ∈ fresh (n-1), (x:ℝ) ^ (-s)
def admitted (s : ℝ) (n : ℕ) := ∑ x ∈ fresh (n-1), score n x ^ s
def liftFactor (s : ℝ) := 1 + (1-price s)⁻¹

lemma geom_upper {q : ℝ} (hp : 0 ≤ q) (hq : q < 1) (k : ℕ) :
    ∑ j ∈ range k, q ^ j ≤ (1-q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hp hq]
  exact (summable_geometric_of_lt_one hp hq).sum_le_tsum _ fun _ _ => pow_nonneg hp _

lemma liftFactor_pos (hs : 0 < s) : 0 < liftFactor s :=
  add_pos one_pos (inv_pos.mpr (sub_pos.mpr (price_lt hs)))

lemma clock_price (s : ℝ) (k : ℕ) :
    ((2:ℝ)^k) ^ (-s) = price s ^ k := by
  rw [price_eq,← rpow_natCast_mul (by norm_num),mul_comm, rpow_mul_natCast (by norm_num)]

lemma lift_sum (hn : 0 < n) (hs : 0 < s) (r : ℕ) {S : Finset ℕ}
    (hp : ∀ x ∈ S, x ∈ fresh n ∧ parent n x = r) :
    ∑ x ∈ S, (liftNo n x:ℝ)^(-s) ≤ liftFactor s := by
  suffices h : ∀ d : ℕ, ∀ T : Finset ℕ, T ⊆ S → T.card = d →
      ∑ x ∈ T, (liftNo n x:ℝ)^(-s) ≤ 1 + ∑ j ∈ range (d-1), price s^j from
    (h _ S (Subset.refl _) rfl).trans (add_le_add_right
      (geom_upper (price_pos s).le (price_lt hs) _) 1)
  intro d
  induction d with
  | zero =>
    intro T _ he
    simp [card_eq_zero.mp he]
  | succ d ih =>
    intro T ht he
    obtain ⟨x,hx,hm⟩ := exists_max_image T (liftNo n) (card_pos.mp (by omega))
    have her : (T.erase x).card = d := by rw [card_erase_of_mem hx,he]; omega
    rw [← sum_erase_add _ _ hx]
    cases d with
    | zero =>
      simp only [card_eq_zero.mp her,sum_empty,zero_add,Nat.sub_self,range_zero,add_zero]
      have h₁ : (1:ℝ) ≤ liftNo n x := by exact_mod_cast lift_pos hn (hp x (ht hx)).1
      simpa using rpow_le_rpow_of_nonpos one_pos h₁ (neg_nonpos.mpr hs.le)
    | succ k =>
      have hk : 2^k < liftNo n x := by
        by_contra! hh
        have := sparse_card (y := r) (k := k) (S := T) hn
          (fun z hz => hp z (ht hz)) (fun z hz => (hm z hz).trans hh)
        omega
      have hl : (2:ℝ)^k ≤ liftNo n x := by exact_mod_cast hk.le
      rw [Nat.succ_sub_one,sum_range_succ,← add_assoc]
      apply add_le_add (ih _ ((erase_subset _ _).trans ht) her)
      rw [← clock_price]
      exact rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.mpr hs.le)

lemma new_of_parent (hn : 0 < n) (hs : 0 < s) (hz : z ∈ labels n)
    (hx : x ∈ fresh n) (he : parent n x = U^[n] z) :
    (x:ℝ)^(-s) ≤ price s^(dur n z+1) * (liftNo n x:ℝ)^(-s) := by
  have hf := (lifting hn (Finset.mem_sdiff.mp hx).1 hz he).2
  have h₁ : (2:ℝ)^(dur n z+1) * liftNo n x ≤ x := by
    exact_mod_cast (show 2^(dur n z+1) * liftNo n x ≤ x by omega)
  have := lift_pos hn hx
  rw [← clock_price,← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow_of_nonpos (by positivity) h₁ (neg_nonpos.mpr hs.le)

theorem children_sum (hn : 0 < n) (hs : 0 < s) (hz : z ∈ labels n) :
    ∑ x ∈ fresh n with parent n x = U^[n] z, (x:ℝ)^(-s) ≤
      price s^(dur n z+1) * liftFactor s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (lift_sum hn hs (U^[n] z)
    (S := (fresh n).filter fun x => parent n x = U^[n] z) (fun _ h => mem_filter.mp h))
    (pow_nonneg (price_pos _).le _))
  rw [mul_sum]
  exact sum_le_sum fun x hx =>
    new_of_parent hn hs hz (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem inverse_upper (hn : 0 < n) (hs : 0 < s) :
    inverse s (n+1) ≤ liftFactor s * Z s 0 (n+1) := by
  have hall : ∀ x ∈ fresh n, parent n x ∈ Histories.active n :=
    fun _ hx => parent_active hn (Finset.mem_sdiff.mp hx).1
  have hall' : ∀ x ∈ labels (n+1), parent n x ∈ Histories.active n := fun _ => parent_active hn
  rw [inverse,Nat.add_sub_cancel,Z,selected_zero,← sum_fiberwise_of_maps_to hall,
    ← sum_fiberwise_of_maps_to hall',mul_sum]
  apply sum_le_sum
  intro r hr
  have hp := liftFactor_pos hs
  have ht := price_pos s
  rcases ((fresh n).filter (fun x => parent n x = r)).eq_empty_or_nonempty with hf|⟨x,hx⟩
  · rw [hf,sum_empty]
    exact mul_nonneg hp.le (sum_nonneg fun _ _ => pow_nonneg ht.le _)
  obtain ⟨hf,rfl⟩ := mem_filter.mp hx
  have hxl := (Finset.mem_sdiff.mp hf).1
  obtain ⟨z,hz,he⟩ := parent_label hn hxl
  obtain ⟨y,hy,ha,_⟩ := earlier_child hn (mem_children.mpr ⟨hxl,rfl⟩) one_pos
    (.inl (gap_pos (mem_labels.mp hxl).1.1 n))
  have h₁ := (lifting hn (mem_children.mp hy).1 hz ((mem_children.mp hy).2.trans he)).1
  have h₂ : dur (n+1) y = dur n z+1 := by rw [dur_succ,h₁]; exact congrArg _ ha
  have h₃ : price s ^ dur (n+1) y ≤ ∑ u ∈ children n (parent n x), price s ^ dur (n+1) u :=
    single_le_sum (f := fun u => price s ^ dur (n+1) u) (fun _ _ => pow_nonneg ht.le _) hy
  have hc := children_sum hn hs hz
  rw [← he, mul_comm _ (liftFactor s), ← h₂] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left h₃ hp.le)

end
end Collatz.Weights
