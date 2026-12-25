module

public import Collatz.Moment.Moments

/-!
# Combining equal moments in the frequency variable
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {J K : Type*} {L : ℝ}

lemma product_mean (A : Finset J) (ha : A.Nonempty) (f : J → ℝ)
    (hf : ∀ j ∈ A, 0 ≤ f j) :
    ∏ j ∈ A, f j ≤ (A.card:ℝ)⁻¹ * ∑ j ∈ A, (f j)^(A.card:ℝ) := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast (card_pos.mpr ha)
  have he := Real.geom_mean_le_arith_mean_weighted A (fun _ => (A.card:ℝ)⁻¹)
    (fun j => (f j)^(A.card:ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne'])
    (fun j hj => Real.rpow_nonneg (hf j hj) _)
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) he
  apply prod_congr rfl
  intro j hj
  rw [← Real.rpow_mul (hf j hj),mul_inv_cancel₀ hp.ne',Real.rpow_one]

/-- Common-bound form of Hölder. There is no constant raised to
the cardinality of the family. -/
theorem frequency_product (A : Finset J) (B : Finset K) (ha : A.Nonempty)
    (f : J → K → ℝ) (hf : ∀ j ∈ A, ∀ k ∈ B, 0 ≤ f j k)
    (hl : ∀ j ∈ A, ∑ k ∈ B, (f j k)^(A.card:ℝ) ≤ L) :
    ∑ k ∈ B, ∏ j ∈ A, f j k ≤ L := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast (card_pos.mpr ha)
  refine (sum_le_sum (s := B) (fun k hk => product_mean A ha (fun j => f j k)
    (fun j hj => hf j hj k hk))).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hl)
    (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']

lemma exp_average (A : Finset J) (ha : A.Nonempty) (f : J → ℝ) :
    Real.exp (∑ j ∈ A, f j) ≤ (A.card:ℝ)⁻¹ *
      ∑ j ∈ A, Real.exp ((A.card:ℝ)*f j) := by
  rw [Real.exp_sum]
  refine (product_mean A ha (fun j => Real.exp (f j)) (fun _ _ => (Real.exp_pos _).le)).trans_eq ?_
  congr 1
  exact sum_congr rfl (fun j _ => by rw [mul_comm (A.card:ℝ),Real.exp_mul])

end

end Collatz.Moment
