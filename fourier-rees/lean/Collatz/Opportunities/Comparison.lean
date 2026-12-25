module

public import Collatz.Opportunities.Totals

/-!
# Uniform averaging after fixing the number of ones
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Conditioning Matching Fourier

variable {m r : ℕ}

def fiber (m r : ℕ) := Finset.univ.filter (fun w : Bits m => count w = r)

lemma fiber_card (hr : r ≤ m) : (fiber m r).card = m.choose r := by
  have h := fixed_one hr
  have hn : (m.choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  rw [fixed,div_eq_iff hn,one_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  unfold fiber
  exact_mod_cast h

lemma all_words (hr : r ≤ m) :
    (fiber m r).image place = words (r+1) (m+1) := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun w hw => place_mem w (mem_filter.mp hw).2
  rw [card_image_of_injective _ (injective m),fiber_card hr,cardinal]

theorem by_total (hs : 0 < r+1) (ht : r+1 ≤ m+1) (f : Word → ℝ) :
    (sample hs ht).mean f = fixed r (fun w : Bits m => f (place w)) := by
  have hr : r ≤ m := by omega
  change (∑ W ∈ words (r+1) (m+1), ((words (r+1) (m+1)).card : ℝ)⁻¹ * f W) = _
  rw [← mul_sum,cardinal,← all_words hr,sum_image (injective m).injOn,fixed,
    ← sum_filter,div_eq_mul_inv,mul_comm]
  rfl

def fairSample (m : ℕ) : Sample (Bits m) where
  labels := univ
  w := wt (1/2)
  nonneg w _ := (wt_pos fair w).le
  mass := by simpa only [E,mul_one] using (E_const (n := m) (1/2) 1)

theorem masked (hs : 0 < r+1) (ht : r+1 ≤ m+1) (f : Bits m → Word → ℝ) :
    (fairSample m).mean (fun z => (sample hs ht).mean (f z)) =
    fixed r (fun w : Bits m => E (1/2) (fun z => f z (place w))) := by
  have he (w : Bits m) :
      (if count w = r then E (1/2) (fun z => f z (place w)) else 0) =
        E (1/2) (fun z => if count w = r then f z (place w) else 0) := by
    by_cases hh : count w = r <;> simp [hh]
  simp_rw [by_total hs ht]
  simp only [Sample.mean,fairSample,fixed,he]
  simp only [E,← mul_div_assoc,← sum_div]
  congr 1
  simp only [mul_sum]
  exact sum_comm

end

end Collatz.Opportunities
