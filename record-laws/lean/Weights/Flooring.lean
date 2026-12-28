module

public import Weights.Arithmetic

/-! The integer predecessor recursion and the low and high child bounds. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

namespace Grid
variable {i j k a y n : ℕ}

lemma pre_witness (n y : ℕ) : pre (n+1) y = 0 ∨
    ∃ a, 0 < a ∧ a ≤ n+3 ∧ 2^a*y%3 = 1 ∧
      2^a*pre (n+1) y ≤ cutoff + 3*pre n (((2^a*y-1)/3)%3^n) := by
  by_cases he : pre (n+1) y = 0
  · exact Or.inl he
  right
  let f (k : ℕ) := if 2^(k+1)*y%3 = 1 then
    (cutoff + 3*pre n (((2^(k+1)*y-1)/3)%3^n)) / 2^(k+1) else 0
  have hu : pre (n+1) y = (range (n+3)).sup f := by rw [pre]
  obtain ⟨k,hk,hw⟩ := exists_mem_eq_sup _ (nonempty_range_iff.mpr (by omega : n+3 ≠ 0)) f
  rw [hw] at hu
  have hl := mem_range.mp hk
  unfold f at hu
  split at hu
  · exact ⟨k+1,by omega,by omega,by assumption,by rw [hu]; exact Nat.mul_div_le _ _⟩
  exact (he hu).elim

lemma ceiling_frac (i a : ℕ) : ceiling i a = (wall i:ℚ) / divAt a := by
  unfold ceiling t wall divAt
  push_cast
  field_simp

lemma cut_nat (h : (pre 13 y:ℚ)/cutoff < ceiling i a) :
    pre 13 y*divAt a < wall i*cutoff := by
  rw [ceiling_frac,div_lt_div_iff₀ (by unfold cutoff; positivity) (by unfold divAt; positivity)] at h
  exact_mod_cast h

lemma cross_left (h : t j < ceiling i a) : mesh j * 2^a < wall i := by
  unfold t at h
  rw [ceiling_frac,div_lt_div_iff₀ (by norm_num) (by unfold divAt; positivity)] at h
  have he : mesh j * divAt a < wall i*512 := by exact_mod_cast h
  unfold divAt at he
  apply Nat.lt_of_mul_lt_mul_right (a := 512)
  linarith

lemma cross_right (h : ceiling i a < t j) : wall i < mesh j * 2^a := by
  unfold t at h
  rw [ceiling_frac,div_lt_div_iff₀ (by unfold divAt; positivity) (by norm_num)] at h
  have he : wall i*512 < mesh j * divAt a := by exact_mod_cast h
  unfold divAt at he
  apply Nat.lt_of_mul_lt_mul_right (a := 512)
  linarith

lemma bound_low (v : Table)
    (h : (pre 13 (target y k):ℚ)/cutoff < ceiling i (k+1))
    (hj : cell j) (hl : t (j-1) < ceiling i (k+1)) (hr : ceiling (i-1) (k+1) < t j) :
    readV v j (target y k % mod12) ≤ boundAt v i y k := by
  unfold boundAt
  simp only [cut_nat h,ite_true]
  apply le_trans _ (le_max_right _ _)
  have ht : j-1 ∈ range 1152 := mem_range.mpr (by unfold cell at hj; omega)
  apply le_trans _ (le_sup ht)
  rw [Nat.sub_add_cancel hj.1,ite_eq_left ⟨cross_left hl,cross_right hr⟩]

lemma bound_tip (v : Table)
    (h : (pre 13 (target y k):ℚ)/cutoff < ceiling i (k+1))
    (hh : 128 < ceiling i (k+1)) :
    1-(8/25)/ceiling i (k+1) ≤ (boundAt v i y k:ℚ)/val := by
  have hv : (0:ℚ) < val := by unfold val; positivity
  have hw : 0 < wall i := by unfold wall; omega
  have hd : 0 < divAt (k+1) := by unfold divAt; positivity
  have ha : 128 * divAt (k+1) < wall i := by
    rw [ceiling_frac,lt_div_iff₀ (by positivity)] at hh
    exact_mod_cast hh
  have he : (25*wall i-8*divAt (k+1))*val ≤ boundAt v i y k*(25*wall i) := by
    have hz : tip i (k+1) ≤ boundAt v i y k := by
      simp only [boundAt,cut_nat h,ite_true]
      exact le_max_left _ _
    rw [tip,ite_eq_left ha,ceilRoot_iff (by positivity) (by decide),pow_one] at hz
    exact hz
  have hx : (25*(wall i:ℚ)-8*divAt (k+1))*val ≤ (boundAt v i y k:ℚ)*(25*wall i) := by
    have hd' : 8*divAt (k+1) ≤ 25*wall i := by omega
    have ht := Nat.cast_le (α := ℚ) |>.mpr he
    push_cast [hd'] at ht
    exact ht
  rw [ceiling_frac]
  field_simp
  linarith only [hx]

end Grid

end
end Collatz.Weights
