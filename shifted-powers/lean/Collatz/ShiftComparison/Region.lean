module

public import Collatz.ShiftComparison.Exact

/-!
# Restricting a joint law to a translated quadrant
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {f g : ℕ × ℕ → ℝ}

def restrictTo (j : ℕ) (f : ℕ × ℕ → ℝ) (z : ℕ × ℕ) :=
  if 0 < z.1 ∧ j ≤ z.2 then f z else 0

lemma restricted_sum (hf : Summable f) (j : ℕ) : Summable (restrictTo j f) := by
  apply Summable.of_norm_bounded hf.norm
  intro z
  unfold restrictTo
  split <;> simp

theorem regional_gap (hf : Summable f) (hg : Summable g) (j : ℕ) :
    |region j f - region j g| ≤ gap f g := by
  apply (mass_gap (restricted_sum hf j) (restricted_sum hg j)).trans
  apply ((restricted_sum hf j).sub (restricted_sum hg j)).abs.tsum_le_tsum _
    (hf.sub hg).abs
  intro z
  unfold restrictTo
  split <;> simp

lemma scaled_region (j : ℕ) (r : ℝ) (f : ℕ × ℕ → ℝ) :
    region j (fun z => r * f z) = r * region j f := by
  simp only [region,← tsum_mul_left,mul_ite,mul_zero]

lemma sum_from {a : ℕ → ℝ} (ha : Summable a) (j : ℕ) :
    (∑' h : ℕ, if j ≤ h then a h else 0) = ∑' h, a (h+j) := by
  have hs : Summable (fun h : ℕ => if j ≤ h then a h else 0) := by
    apply Summable.of_norm_bounded ha.norm
    intro i
    split <;> simp
  rw [← hs.sum_add_tsum_nat_add j]
  have he : ∑ i ∈ range j, (if j ≤ i then a i else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))
  simp only [he,zero_add,Nat.le_add_left,ite_true]

theorem region_shift (hf : Summable f) (j : ℕ) :
    region j f = ∑' k : ℕ, ∑' h : ℕ, f (k+1,h+j) := by
  change (∑' z, restrictTo j f z) = _
  rw [(restricted_sum hf j).tsum_prod]
  let u := fun k : ℕ => ∑' h : ℕ, f (k,h+j)
  have he (k : ℕ) :
      (∑' h, restrictTo j f (k,h)) = if 1 ≤ k then u k else 0 := by
    by_cases h : 0 < k
    · simp only [restrictTo,h,true_and,ite_eq_left (show 1 ≤ k from h)]
      exact sum_from (hf.prod_factor k) j
    simp [restrictTo,h,not_le.mpr (by omega : k < 1)]
  have hu : Summable u := by
    have hs := hf.comp_injective (i := fun z : ℕ × ℕ => (z.1,z.2+j)) (by
      rintro ⟨k,h⟩ ⟨l,i⟩ e
      simpa using e)
    exact hs.prod
  simp_rw [he]
  exact sum_from hu 1

end

end Collatz.ShiftComparison
