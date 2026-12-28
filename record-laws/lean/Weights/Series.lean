module

public import Weights.Decay

/-! Peak and inverse-power series. The numerical cut is compared directly with the depth of first appearance. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
open Bridge (decay decay_pos)
variable {s Y : ℝ} {n N x : ℕ}

def invLabel (s : ℝ) (x : ℕ) : ℝ := if occurs x then (x:ℝ)^(-s) else 0
def topLabel (s : ℝ) (x : ℕ) := peak x ^ s

lemma inv_nn (s : ℝ) (x : ℕ) : 0 ≤ invLabel s x := by unfold invLabel; split <;> positivity
lemma top_nn (s : ℝ) (x : ℕ) : 0 ≤ topLabel s x := rpow_nonneg (peak_nn _) _

lemma top_le (hs : 0 < s) (x : ℕ) : topLabel s x ≤ invLabel s x := by
  by_cases h : occurs x
  · rw [invLabel,ite_eq_left h,topLabel,rpow_neg (by positivity),← inv_rpow (by positivity)]
    exact rpow_le_rpow (peak_nn _) (peak_inv x) hs.le
  have he := (peak_nn x).antisymm (not_lt.mp (mt peak_pos.mp h))
  rw [invLabel,ite_eq_right h,topLabel,← he,zero_rpow hs.ne']

lemma inv_mono (hs : theta ≤ s) (x : ℕ) : invLabel s x ≤ invLabel theta x := by
  unfold invLabel
  split
  · rename_i h
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (occurs_pos h : 1 ≤ x)) (neg_le_neg hs)
  exact le_rfl

lemma entry_sum_le (s : ℝ) (t : Finset ℕ) (h : ∀ x ∈ t, occurs x) :
    ∑ x ∈ t, invLabel s x ≤ ∑ j ∈ t.image arrival, inverse s j := by
  rw [sum_by_image t arrival]
  apply sum_le_sum
  intro j _
  have ht : t.filter (fun x => arrival x = j) ⊆ fresh (j-1) := by
    intro x hx
    obtain ⟨hh,rfl⟩ := mem_filter.mp hx
    exact arrival_fresh (h _ hh)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (f := fun x : ℕ => (x:ℝ)^(-s))
    fun _ _ _ => by positivity)
  exact sum_le_sum fun x hx => (ite_eq_left (h x (mem_filter.mp hx).1)).le

lemma critical_sum_bound (cert : Grid.Certificate) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Finset ℕ) (N : ℕ), (∀ x ∈ t, occurs x ∧ N ≤ arrival x) →
      ∑ x ∈ t, invLabel theta x ≤ C*(rt N)⁻¹ := by
  obtain ⟨C,hC,h⟩ := theta_bound cert
  refine ⟨C*6,by positivity,?_⟩
  intro t N ht
  apply (entry_sum_le theta t (fun x hx => (ht x hx).1)).trans
  apply (sum_le_sum fun j _ => h j).trans
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply range_tail
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (ht _ hx).2

theorem entropy_summable (cert : Grid.Certificate) : Summable (invLabel theta) := by
  obtain ⟨C,_,h⟩ := critical_sum_bound cert
  apply summable_of_sum_le (c := C*(rt 0)⁻¹) (inv_nn theta)
  intro t
  rw [← sum_filter_of_ne (p := occurs)]
  · exact h _ _ (fun i hi => ⟨(mem_filter.mp hi).2,Nat.zero_le _⟩)
  intro x _ hx
  by_contra ho
  exact hx (ite_eq_right ho)

lemma inv_sum (cert : Grid.Certificate) (hs : theta ≤ s) : Summable (invLabel s) :=
  Summable.of_nonneg_of_le (inv_nn s) (inv_mono hs) (entropy_summable cert)

lemma top_sum (cert : Grid.Certificate) (hs : theta ≤ s) : Summable (topLabel s) :=
  Summable.of_nonneg_of_le (top_nn s) (top_le (theta_pos.trans_le hs)) (inv_sum cert hs)

def beyond (f : ℕ → ℝ) (Y : ℝ) (x : ℕ) : ℝ := if Y < x then f x else 0
def seriesTail (f : ℕ → ℝ) (Y : ℝ) := ∑' x, beyond f Y x

lemma tail_summable {f : ℕ → ℝ} (hf : Summable f) (h : ∀ x, 0 ≤ f x) (Y : ℝ) :
    Summable (beyond f Y) :=
  Summable.of_nonneg_of_le (fun i => ite_nonneg (h i) le_rfl)
    (fun i => by unfold beyond; split; exact le_rfl; exact h i) hf

lemma tail_compare (cert : Grid.Certificate) (Y : ℝ) :
    seriesTail (topLabel theta) Y ≤ seriesTail (invLabel theta) Y :=
  (tail_summable (top_sum cert le_rfl) (top_nn _) Y).tsum_le_tsum
    (fun i => by unfold beyond; split; exact top_le theta_pos i; exact le_rfl)
    (tail_summable (entropy_summable cert) (inv_nn _) Y)

lemma tail_upper (cert : Grid.Certificate) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ Y : ℝ, 3^N ≤ Y →
      seriesTail (invLabel theta) Y ≤ C*(rt N)⁻¹ := by
  obtain ⟨C,hC,h⟩ := critical_sum_bound cert
  refine ⟨C*2,by positivity,?_⟩
  intro N Y hy
  apply Real.tsum_le_of_sum_le (f := beyond (invLabel theta) Y) (fun i => ite_nonneg (inv_nn theta i) le_rfl)
  intro t
  let T := t.filter (fun x : ℕ => Y < x ∧ occurs x)
  have ht : ∀ x ∈ T, occurs x ∧ N/2 ≤ arrival x := by
    intro x hx
    obtain ⟨_,hl,ho⟩ := mem_filter.mp hx
    have hm : 3^N < x := by exact_mod_cast hy.trans_lt hl
    have hu := upper_clock (arrival_mem ho) hm
    exact ⟨ho,by omega⟩
  have he : ∑ i ∈ t, beyond (invLabel theta) Y i = ∑ i ∈ T, invLabel theta i := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : occurs i <;> simp [beyond,invLabel,h]
  rw [he,mul_assoc]
  apply (h _ _ ht).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (rt_pos _) (rt_pos _),one_mul]
  exact rt_ratio (by omega)

end
end Collatz.Weights
