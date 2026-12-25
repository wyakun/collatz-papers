module

public import Collatz.Rees.Fixed

/-!
# The fixed-total Fourier bound for the actual Syracuse step
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

variable {I : Type*} (P : Sample I) (G : I → Schedule)
    {s S h p F b : ℕ} {R : ℝ}

/-- This is the least positive realizing start and its actual Syracuse iterate. -/
theorem actual_bound (hs : 0 < s) (hp : 0 < p) (hb : b%2 = 1)
    (h0 : ∀ i ∈ P.labels, (G i).E 0 = 0) (ht : ∀ i ∈ P.labels, (G i).E s = S)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error (signal G s h p) F ≤ 1) (a : ℕ) :
    |P.prob (fun i => (G i).initial s ≡ a [MOD M h] ∧
      U^[s] ((G i).initial s) ≡ b [MOD N p]) - 2*(1/(K h p:ℝ))| ≤
      2*boxError P G s h p F R := by
  classical
  simp only [Sample.prob,Sample.mean,mul_ite,mul_one,mul_zero]
  apply Schedule.joint_error _ _ _ hs hp hb h0 ht
  intro x y
  simpa only [Sample.prob,Sample.mean,mul_ite,mul_one,mul_zero] using
    canonical_bound P G ht hR hF he x y

theorem odd_bound (hs : 0 < s) (hp : 0 < p) (hb : b%2 = 1)
    (h0 : ∀ i ∈ P.labels, (G i).E 0 = 0) (ht : ∀ i ∈ P.labels, (G i).E s = S)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error (signal G s 0 p) F ≤ 1) :
    |P.prob (fun i => U^[s] ((G i).initial s) ≡ b [MOD N p]) - 2/(N p:ℝ)| ≤
      2*(1/(N p:ℝ) * P.error (signal G s 0 p) F + 7/R) := by
  have h := actual_bound P G hs hp hb h0 ht hR hF he 0
  simpa only [boxError,K,M,pow_zero,one_mul,Nat.modEq_one,true_and,mul_one_div] using h

end

end Collatz.Rees
