module

public import Collatz.Bridge.Rotation

/-!
# One-sided ladder recurrence

The second word has length j. Its height u lies in [0,x).
The preceding block has unrestricted increments and total x-u.
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical

noncomputable section

variable (D : Line) (p : ℝ)

lemma two_mass (m : ℕ) (v : Word) (x : ℝ) :
    (∑ u ∈ bag m, if D.Two (u,v) ∧ D.rise u + D.rise v = x then
      weight p u * weight p v else 0) =
    if D.Up v then weight p v *
      (if 0 ≤ D.rise v ∧ D.rise v < x then D.atom p m (x-D.rise v) else 0) else 0 := by
  by_cases hv : D.Up v
  · rw [ite_eq_left hv]
    by_cases h : D.rise v < x
    · rw [ite_eq_left (And.intro hv.nonneg h),atom,law,sum_filter,mul_sum]
      apply sum_congr rfl
      intro u _
      have he : (D.Two (u,v) ∧ D.rise u + D.rise v = x) ↔ D.rise u = x-D.rise v := by
        constructor
        · exact fun hh => eq_sub_of_add_eq hh.2
        intro hh
        exact ⟨⟨by change 0 < D.rise u; linarith,hv⟩,by linarith⟩
      simp only [he,mul_ite,mul_zero,mul_comm (weight p u) (weight p v)]
    · rw [ite_eq_right (fun hh => h hh.2),mul_zero]
      apply sum_eq_zero
      intro u _
      apply ite_eq_right
      intro hh
      have hu : 0 < D.rise u := hh.1.1
      exact h (by linarith [hh.2])
  · simp [Two,hv]

theorem ladder (n : ℕ) (x : ℝ) :
    n * D.Q p n x =
      ∑ j ∈ range n, ∑ u ∈ D.levels j with 0 ≤ u ∧ u < x,
        D.Q p j u * D.atom p (n-j) (x-u) := by
  rw [marked_identity,twoSet,sum_filter,pairs_sum]
  apply sum_congr rfl
  intro j _
  have he := by_height D p j
    (fun u => if 0 ≤ u ∧ u < x then D.atom p (n-j) (x-u) else 0)
  simp only [sum_filter] at he
  simp_rw [two_mass]
  rw [he,sum_filter]
  simp only [mul_ite,mul_zero]

end

end Collatz.Bridge.Line
