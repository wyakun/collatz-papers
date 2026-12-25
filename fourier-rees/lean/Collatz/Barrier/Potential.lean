module

public import Collatz.Barrier.Walk

/-!
# A quadratic cost covering both drift and survival
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {I : Type*} (P : Sample I) (d : I → ℝ) {t K a L x r : ℝ}

lemma energy_identity (t K a L x : ℝ) :
    P.mean (fun i => envelope t K a L (x+d i)) =
    envelope t K a L x + t/a * P.mean d +
      K*((a-2*x)*P.mean d - P.mean (fun i => d i^2)) := by
  have h : (fun i => envelope t K a L (x+d i)) =
      (fun i => envelope t K a L x + (t/a + K*(a-2*x))*d i + (-K)*(d i)^2) := by
    funext i
    unfold envelope
    ring
  rw [h,P.mean_add,P.mean_add,P.mean_const,← mul_mean,← mul_mean]
  ring

lemma energy_drop (hx : 0 ≤ x) (hx' : x ≤ a)
    (hν : a*|P.mean d| ≤ r) (hv : 2*r ≤ variance P d) :
    (a-2*x)*P.mean d - P.mean (fun i => d i^2) ≤ -r := by
  have h : (a-2*x)*P.mean d ≤ r := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_nonneg _)).trans hν
  rw [variance_eq] at hv
  linarith only [h,hv,sq_nonneg (P.mean d)]

lemma step (ht : 0 ≤ t) (hK : 0 ≤ K) (ha : 0 < a)
    (hx : 0 ≤ x) (hx' : x ≤ a)
    (hν : a*|P.mean d| ≤ r) (hv : 2*r ≤ variance P d)
    (hpay : 1+t/a*|P.mean d| ≤ K*r) :
    P.mean (fun i => envelope t K a L (x+d i)) + 1 ≤ envelope t K a L x := by
  rw [energy_identity]
  have h := mul_le_mul_of_nonneg_left (energy_drop P d hx hx' hν hv) hK
  have h' := mul_le_mul_of_nonneg_left (le_abs_self (P.mean d)) (div_nonneg ht ha.le)
  linarith only [h,h',hpay]

end

end Collatz.Barrier
