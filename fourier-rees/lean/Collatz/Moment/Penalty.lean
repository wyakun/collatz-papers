module

public import Collatz.Moment.Jensen

/-!
# Tilting the probability weights by the recording cost
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {I : Type*} (P : Sample I) {r C : ℝ}

lemma mean_nonneg (f : I → ℝ) (hf : ∀ i ∈ P.labels, 0 ≤ f i) : 0 ≤ P.mean f :=
  sum_nonneg fun i hi => mul_nonneg (P.nonneg i hi) (hf i hi)

lemma mul_mean (c : ℝ) (f : I → ℝ) :
    c*P.mean f = P.mean (fun i => c*f i) := by
  simp only [Sample.mean,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma exp_split (x r : ℝ) : Real.exp x * Real.exp (-x)^r = Real.exp (-(r-1)*x) := by
  rw [← Real.exp_mul,← Real.exp_add]
  congr 1
  ring

/-- Absorb any rate into the cost c. The weight f may vanish, and
r is real. This is the weighted form of the Hölder step. -/
theorem penalty (f c : I → ℝ) (hr : 1 ≤ r)
    (hf : ∀ i ∈ P.labels, 0 ≤ f i ∧ f i ≤ 1)
    (hc : P.mean (fun i => f i * Real.exp (c i)) ≤ C) :
    (P.mean f)^r ≤ C^(r-1)*P.mean (fun i => Real.exp (-(r-1)*c i)) := by
  let w := fun i => P.w i * (f i * Real.exp (c i))
  have hw (i : I) (hi : i ∈ P.labels) : 0 ≤ w i :=
    mul_nonneg (P.nonneg _ hi) (mul_nonneg (hf _ hi).1 (Real.exp_pos _).le)
  have h := power_mean P.labels w (fun i => Real.exp (-c i)) hr hw
    (fun _ _ => (Real.exp_pos _).le)
  have he (i : I) : w i * Real.exp (-c i) = P.w i * f i := by
    unfold w
    rw [mul_assoc,mul_assoc,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,mul_one]
  simp_rw [he] at h
  apply h.trans
  apply mul_le_mul (Real.rpow_le_rpow (sum_nonneg hw) hc (by linarith))
  · apply sum_le_sum
    intro i hi
    unfold w
    rw [mul_assoc,mul_assoc,exp_split]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
      (hf i hi).2) (P.nonneg _ hi)
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi)
      (Real.rpow_nonneg (Real.exp_pos _).le _)
  exact Real.rpow_nonneg ((sum_nonneg hw).trans hc) _

end

end Collatz.Moment
