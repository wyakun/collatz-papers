module

public import Collatz.RealMarks.Book

/-!
# An interval cover for the paths with few white marks
-/

@[expose] public section

namespace Collatz.RealMarks

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)

noncomputable section

variable {n : ℕ} {a : ℕ → ℝ} {x : ℝ}

theorem Schedule.in_short (s : Schedule a (12*n)) (h : 20*whites a (12*n) x ≤ n) :
    code a (12*n) x ∈ short n := by
  exact mem_filter.mpr ⟨mem_univ _,by have := s.cost_le x; omega⟩

/-- Combine a bound on one final interval with the code count. -/
theorem Schedule.cover {α : Type} (s : Schedule a (12*n))
    (v : α → ℝ) (S : Finset α) (f : α → ℝ)
    (hb : ∀ i ∈ S, |v i| ≤ 3*δ)
    (hw : ∀ i ∈ S, 20*whites a (12*n) (v i) ≤ n)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, (4:ℝ)^(12*n) * |v i-v j| ≤ 1) →
      ∑ i ∈ T, f i ≤ C) :
    ∑ i ∈ S, f i ≤ ((2:ℝ)^n)^2 * C := by
  let g (i : α) := code a (12*n) (v i)
  have hg (i : α) (hi : i ∈ S) : g i ∈ short n := s.in_short (hw i hi)
  rw [← sum_fiberwise_of_maps_to hg]
  have h (c : Code (12*n)) (_ : c ∈ short n) : ∑ i ∈ S with g i = c, f i ≤ C := by
    apply hf _ (filter_subset _ _)
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact s.close (hb i hi) (hb j hj) (hi'.trans hj'.symm)
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (short_bound n) hC

end

end Collatz.RealMarks
