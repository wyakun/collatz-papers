module

public import Collatz.Exchange.Tilt

/-!
# A power inequality retaining the admissible paths
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

variable {n r : ℕ} {p U : ℝ}

/-- The factor f is retained on the right. It is exactly zero on
paths for which we cannot decode a frequency. -/
lemma penalty (hp : Bias p) (hr : 1 ≤ (r:ℝ)) (f J : Bits n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hu : E p (fun x => f x * exp (J x)) ≤ U) :
    (E p f)^(r:ℝ) ≤ U^((r:ℝ)-1)*E p (fun x => f x * exp (-((r:ℝ)-1)*J x)) := by
  let v := fun x => wt p x * (f x * exp (J x))
  have hv (x : Bits n) (_ : x ∈ univ) : 0 ≤ v x :=
    mul_nonneg (wt_pos hp _).le (mul_nonneg (hf x) (exp_pos _).le)
  have hh := Moment.power_mean univ v (fun x => exp (-J x)) hr hv
    (fun x _ => (exp_pos _).le)
  have he (x : Bits n) : v x * exp (-J x) = wt p x * f x := by
    unfold v
    rw [mul_assoc,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have he' (x : Bits n) : v x * exp (-J x)^(r:ℝ) =
      wt p x * (f x * exp (-((r:ℝ)-1)*J x)) := by
    unfold v
    rw [mul_assoc,mul_assoc,Moment.exp_split]
  simp_rw [he,he'] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right (rpow_le_rpow (sum_nonneg hv) hu (sub_nonneg.mpr hr))
  exact Conditioning.E_nonneg hp fun x => mul_nonneg (hf x) (exp_pos _).le

end

end Collatz.Exchange
