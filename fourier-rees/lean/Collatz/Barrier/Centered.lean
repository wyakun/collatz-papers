module

public import Collatz.Barrier.Bound

/-!
# A ceiling for the centered walk
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {I : Type*} (P : Sample I) (d : I → ℝ) {n : ℕ} {L r u : ℝ}

def reversed (i : I) := P.mean d - d i

lemma reverse_bound (hb : ∀ i ∈ P.labels, |d i| ≤ L) (i : I) (hi : i ∈ P.labels) :
    |reversed P d i| ≤ 2*L :=
  (abs_sub _ _).trans ((add_le_add (mean_abs_le P d hb) (hb i hi)).trans_eq (two_mul L).symm)

lemma reverse_mean : P.mean (reversed P d) = 0 := by
  have e : reversed P d = fun i => P.mean d + (-1)*d i := by
    funext i
    simp [reversed,sub_eq_add_neg]
  rw [e,P.mean_add,P.mean_const,← mul_mean]
  ring

lemma reverse_var : variance P (reversed P d) = variance P d := by
  simp only [variance,reverse_mean,sub_zero,reversed]
  congr 1
  funext i
  ring

/-- Reversing the sign after centering converts the upper barrier to
a lower barrier at distance u. -/
theorem maximum (hn : 1 ≤ n) (hL : 0 ≤ L) (hr : 0 < r) (hu : 0 ≤ u)
    (hb : ∀ i ∈ P.labels, |d i| ≤ L) (hv : 2*r ≤ variance P d) :
    survive P (reversed P d) n u ≤ (u+2*L)*factor (2*L) r / Real.sqrt n := by
  have e := survival P (reversed P d) hn (by positivity) hr hu (reverse_bound P d hb)
    (by rw [reverse_var]; exact hv)
  rwa [reverse_mean,abs_zero,add_zero,mul_one_div] at e

end

end Collatz.Barrier
