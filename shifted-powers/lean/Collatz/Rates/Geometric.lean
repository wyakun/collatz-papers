module

public import Collatz.Rates.Words

/-!
# Uniform finite sums with polynomial weights

An explicit antiderivative bounds both a geometric convolution and its
last term. No interchange of infinite sums is required.
-/

@[expose] public section

namespace Collatz.Rates

open Finset

variable {r : ℝ}

noncomputable def poly (n : ℕ) := ((n:ℝ)+1)^2

noncomputable def geom (r : ℝ) := (1+r)/(1-r)^3

lemma geom_pos (hr : Bias r) : 0 < geom r := by
  have h1 := hr.1
  have h2 := hr.compl.1
  unfold geom
  positivity

lemma poly_pos (n : ℕ) : 0 < poly n := by unfold poly; positivity

lemma poly_linear (n : ℕ) : (n:ℝ)+1 ≤ poly n := by
  unfold poly
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma poly_one (n : ℕ) : 1 ≤ poly n := by
  exact (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (poly_linear n)

private noncomputable def residue (r : ℝ) (n : ℕ) :=
  r^n * ((1-r)^2 * (n:ℝ)^2 + 2*(1-r)*n + (1+r))

private lemma residue_step (r : ℝ) (n : ℕ) :
    (1-r)^3 * (r^n * poly n) = residue r n - residue r (n+1) := by
  unfold residue poly
  rw [pow_succ,Nat.cast_succ]
  ring

theorem geom_bound (hr : Bias r) (N : ℕ) :
    ∑ i ∈ range N, r^i * poly i ≤ geom r := by
  have h1 := hr.1
  have h2 := hr.compl.1
  rw [geom,le_div_iff₀ (by positivity),mul_comm,mul_sum]
  simp only [residue_step,sum_range_sub']
  have h0 : residue r 0 = 1+r := by simp [residue]
  have hn : 0 ≤ residue r N := by unfold residue; positivity
  linarith

lemma geom_term (hr : Bias r) (n : ℕ) : r^n * poly n ≤ geom r :=
  (single_le_sum (s := range (n+1)) (f := fun i => r^i * poly i)
    (fun i _ => mul_nonneg (pow_pos hr.1 _).le (poly_pos i).le)
      (mem_range.mpr (Nat.lt_succ_self n))).trans (geom_bound hr _)

lemma geom_plain (hr : Bias r) (N : ℕ) : ∑ i ∈ range N, r^i ≤ geom r :=
  le_trans (sum_le_sum fun n _ => le_mul_of_one_le_right (pow_pos hr.1 _).le (poly_one n))
    (geom_bound hr N)

end Collatz.Rates
