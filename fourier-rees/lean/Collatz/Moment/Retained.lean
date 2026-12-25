module

public import Collatz.Moment.Penalty

/-!
# Retaining the test function in the weighted moment inequality

This finite-law version of the first inequality in Lemma 6.4 even
allows weights f greater than one. Keeping f on the right allows
the subsequent code estimate to ignore inadmissible words.
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Real

noncomputable section

theorem retained {I : Type*} (P : Sample I) {r C : ℝ} (f c : I → ℝ)
    (hr : 1 ≤ r) (hf : ∀ i ∈ P.labels, 0 ≤ f i)
    (hc : P.mean (fun i => f i * exp (c i)) ≤ C) :
    (P.mean f)^r ≤ C^(r-1)*P.mean (fun i => f i * exp (-(r-1)*c i)) := by
  let w := fun i => P.w i * (f i * exp (c i))
  have hw (i : I) (hi : i ∈ P.labels) : 0 ≤ w i :=
    mul_nonneg (P.nonneg _ hi) (mul_nonneg (hf _ hi) (exp_pos _).le)
  have h := power_mean P.labels w (fun i => exp (-c i)) hr hw
    (fun _ _ => (exp_pos _).le)
  have he (i : I) : w i * exp (-c i) = P.w i * f i := by
    unfold w
    rw [mul_assoc,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have he' (i : I) : w i * exp (-c i)^r = P.w i * (f i * exp (-(r-1)*c i)) := by
    rw [← exp_split]
    exact (mul_assoc _ _ _).trans (congrArg (P.w i * ·) (mul_assoc _ _ _))
  simp_rw [he,he'] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (sum_nonneg hw) hc (by linarith))
    (mean_nonneg P _ fun i hi => mul_nonneg (hf i hi) (exp_pos _).le)

end

end Collatz.Moment
