module

public import Collatz.Opportunities.Comparison

/-!
# A polynomial conditioning cost uniform in the number of zeros
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Conditioning Matching Fourier

variable {p : ℝ} {r m : ℕ}

lemma low_count (w : Bits m) (k : ℕ) : (k:ℝ) ≤ (count w:ℝ) +
    k * ∑ j ∈ range k, (if count w = j then (1:ℝ) else 0) := by
  by_cases h : count w < k
  · rw [sum_eq_single_of_mem (count w) (mem_range.mpr h)
      (fun j _ hn => ite_eq_right (Ne.symm hn)),ite_eq_left rfl,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  apply (show (k:ℝ) ≤ count w by exact_mod_cast le_of_not_gt h).trans
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => by split <;> norm_num))

lemma low_mass (hp : Bias p) (hm : (m:ℝ)*p=r) (hr : r ≤ m) (k : ℕ) :
    (k:ℝ) ≤ r + k*((k:ℝ)*atom p m r) := by
  have hb := E_mono hp (fun w : Bits m => low_count w k)
  rw [E_const,E_add,mean,hm,E_mul,E_sum] at hb
  have hv : (∑ j ∈ range k, atom p m j) ≤ (k:ℝ)*atom p m r :=
    (sum_le_sum (s := range k) (fun j _ => at_mean hp hm hr j)).trans_eq (by simp)
  have he (j : ℕ) : E p (fun w : Bits m => if count w = j then (1:ℝ) else 0) = atom p m j := by
    apply E_congr
    intro w
    by_cases hh : count w = j <;> simp [hh]
  simp_rw [he] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)))

theorem mean_mass (hp : Bias p) (hm : (m:ℝ)*p=r) (hr : r ≤ m) :
    1 ≤ 4*((r:ℝ)+1)*atom p m r := by
  have h := low_mass hp hm hr (2*(r+1))
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  linarith only [h]

theorem uniform_compare (hp : Bias p) (hm : (m:ℝ)*p=r) (hr : r ≤ m)
    (f g : Bits m → Bits m → ℝ) (hf : ∀ w z, 0 ≤ f w z)
    (hg : ∀ w z, 0 ≤ g w z) (hfg : ∀ w, count w = r → ∀ z, f w z ≤ g w z)
    (hu : pair p g ≤ 1) :
    fixed r (fun w => E (1/2) (f w)) ≤ 4*((r:ℝ)+1) := by
  let t (w : Bits m) := E (1/2) (f w)
  have h : atom p m r * fixed r t ≤ 1 := by
    rw [conditional p hr]
    apply le_trans _ hu
    apply E_mono hp
    intro w
    split
    · exact E_mono fair (hfg w (by assumption))
    exact E_nonneg fair (hg w)
  have hn : 0 ≤ fixed r t := by
    refine div_nonneg (sum_nonneg fun w _ => ?_) (by positivity)
    split
    · exact E_nonneg fair (hf w)
    exact le_rfl
  apply (le_mul_of_one_le_left hn (mean_mass hp hm hr)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h

end

end Collatz.Opportunities
