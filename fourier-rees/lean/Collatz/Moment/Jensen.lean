module

public import Collatz.Fourier.Sample
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Weighted powers on a finite set
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {I : Type*} {r : ℝ}

lemma power_mean (A : Finset I) (w x : I → ℝ) (hr : 1 ≤ r)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hx : ∀ i ∈ A, 0 ≤ x i) :
    (∑ i ∈ A, w i * x i) ^ r ≤ (∑ i ∈ A, w i) ^ (r-1) *
      ∑ i ∈ A, w i * (x i ^ r) := by
  let m := ∑ i ∈ A, w i
  have hm : 0 ≤ m := sum_nonneg hw
  have hn : 0 ≤ ∑ i ∈ A, w i*x i := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  rcases hm.eq_or_lt with hz|hp
  · have h₀ := (sum_eq_zero_iff_of_nonneg hw).mp hz.symm
    rw [sum_eq_zero (s := A) (f := fun i => w i*x i) (fun i hi => by rw [h₀ i hi,zero_mul]),
      Real.zero_rpow (by linarith : r ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg hm _) (sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) _))
  have h₁ : ∀ i ∈ A, 0 ≤ m⁻¹ * w i :=
    fun i hi => mul_nonneg (by positivity) (hw i hi)
  have h₂ : ∑ i ∈ A, m⁻¹ * w i = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'
  have h := (convexOn_rpow hr).map_sum_le (p := x) h₁ h₂ (fun i hi => hx i hi)
  simp only [smul_eq_mul,mul_assoc,← mul_sum] at h
  rw [Real.mul_rpow (by positivity) hn,Real.inv_rpow hp.le,inv_mul_le_iff₀
    (Real.rpow_pos_of_pos hp r)] at h
  change _ ≤ m ^ (r-1) * _
  rwa [Real.rpow_sub_one hp.ne',div_eq_mul_inv,mul_assoc]

lemma sample_jensen (P : Sample I) (f : I → ℝ) (hr : 1 ≤ r)
    (hf : ∀ i ∈ P.labels, 0 ≤ f i) :
    P.mean f ^ r ≤ P.mean (fun i => f i ^ r) := by
  simpa only [P.mass,Real.one_rpow,one_mul,Sample.mean] using
    power_mean P.labels P.w f hr P.nonneg hf

end

end Collatz.Moment
