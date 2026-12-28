module

public import Weights.Transfer

/-! Two geometric tails, uniform in the centre and in the finite set of lattice sites. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)
variable {a b k : ℝ}

def geom (t : ℝ) := (1-exp (-t))⁻¹
lemma geom_pos {t : ℝ} (ht : 0 < t) : 0 < geom t :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

lemma image_geom {ι : Type*} (s : Finset ι) (f : ι → ℝ) (j : ι → ℕ)
    (hj : Set.InjOn j s) (ha : 0 < a) (hf : ∀ i ∈ s, f i ≤ exp (-a * (j i:ℝ))) :
    ∑ i ∈ s, f i ≤ geom a := by
  apply (sum_le_sum hf).trans
  have hr := exp_lt_one_iff.mpr (by linarith : -a < 0)
  rw [geom,← tsum_geometric_of_lt_one (exp_pos _).le hr]
  apply le_trans _ ((summable_geometric_of_lt_one (exp_pos _).le hr).sum_le_tsum
    (s.image j) (fun _ _ => by positivity))
  rw [sum_image hj]
  exact sum_le_sum fun i _ => by rw [mul_comm,exp_nat_mul]

lemma lattice_geom (ha : 0 ≤ a) (hb : 0 < b) (hk : 0 < k) (s : Finset ℕ) :
    ∑ i ∈ s, exp (-k*|a-i*b|) ≤ 2*geom (k*b) := by
  let m := ⌊a/b⌋₊
  have hl : (m:ℝ)*b ≤ a := (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg ha hb.le))
  have hu : a < ((m:ℝ)+1)*b := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
  rw [← sum_filter_add_sum_filter_not s (fun i => i ≤ m),two_mul]
  apply add_le_add
  · apply image_geom _ _ (fun i => m-i) _ (mul_pos hk hb)
    · intro i hi
      have he := (mem_filter.mp hi).2
      rw [Nat.cast_sub he,exp_le_exp]
      have hh : ((m:ℝ)-i)*b ≤ |a-i*b| := by
        apply le_trans _ (le_abs_self _)
        linarith
      linarith only [mul_le_mul_of_nonneg_left hh hk.le]
    · intro x hx y hy h
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hy).2
      dsimp only at h
      omega
  · apply image_geom _ _ (fun i => i-(m+1)) _ (mul_pos hk hb)
    · intro i hi
      have he : m+1 ≤ i := Nat.lt_of_not_ge (mem_filter.mp hi).2
      rw [Nat.cast_sub he, Nat.cast_add,Nat.cast_one,exp_le_exp]
      have hh : ((i:ℝ)-(m+1))*b ≤ |a-i*b| := by
        apply le_trans _ (neg_le_abs _)
        linarith
      linarith only [mul_le_mul_of_nonneg_left hh hk.le]
    · intro x hx y hy h
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hy).2
      dsimp only at h
      omega

lemma sum_by_image {ι : Type*} (s : Finset ι) (m : ι → ℕ) (f : ι → ℝ) :
    ∑ x ∈ s, f x = ∑ j ∈ s.image m, ∑ x ∈ s with m x = j, f x :=
  (sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem m hx) _).symm

lemma exponential_groups {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    {f : ι → ℝ} {C : ℝ} (hc : 0 ≤ C) (ha : 0 < a)
    (hf : ∀ j, ∑ i ∈ s with m i = j, f i ≤ C*exp (-a*j)) :
    ∑ i ∈ s, f i ≤ C*geom a := by
  rw [sum_by_image s m]
  apply (sum_le_sum fun j _ => hf j).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (image_geom _ _ id (Set.injOn_id _) ha (fun _ _ => le_rfl)) hc

end
end Collatz.Weights
