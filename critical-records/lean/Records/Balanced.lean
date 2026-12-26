module

public import Records.Aggregate

/-! Two choices of normalization, for one translated interval and for a shell of least positive representatives. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {n S m X b : ℕ} {t H D α v C c δ : ℝ} {A : Request} {W : ℕ → Request}

def ratio (D c : ℝ) := (2*D+1)*(1+inflation D)/c

structure Balanced (W : ℕ → Request) (D c : ℝ) (n : ℕ) (t : ℝ) : Prop where
  pos : 0 < main W D n t
  bound : cost W D n ≤ ratio D c * main W D n t

lemma ratio_pos (hd : 0 ≤ D) (hc : 0 < c) : 0 < ratio D c := by
  have := inflation_pos D
  unfold ratio; positivity

lemma balance {z : ℝ} (hd : 0 ≤ D) (hc : 0 < c) (hz : 0 < z)
    (hl : c*z ≤ main W D n t)
    (hs : ∀ S ∈ Band.slots D n, unitWeight (W S) S * Band.size n ≤ (1+inflation D)*z) :
    Balanced W D c n t := by
  have hi := inflation_pos D
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_⟩
  apply le_trans (sum_le_sum hs)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Band.slots_card hd _) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (ratio_pos hd hc).le)
  unfold ratio
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hc.ne']

lemma price_odd (A : Request) : A.price 1 = A.price 0 * 2 := by
  simpa [N] using A.price_add 0 1

lemma fixed_main (A : Request) (D : ℝ) (n : ℕ) (t : ℝ) :
    main (fun _ => A) D n t = (A.Y/A.price 0)*Band.density D n t := by
  unfold main Band.density
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  rw [unitWeight,price_odd,N,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  have := A.price_pos 0
  field_simp

lemma fixed_balance {B : ℝ} (hd : 0 ≤ D) (hc : 0 < c) (hy : 0 < A.Y)
    (h : Band.Bounds D c B t n) : Balanced (fun _ => A) D c n t := by
  have hp := A.price_pos 0
  have hz := Band.densityScale_pos n
  apply balance (z := (A.Y/A.price 0)*Band.densityScale n) hd hc (by positivity)
  · rw [fixed_main,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.lo (by positivity)
  intro S hs
  rw [unitWeight,price_odd,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (scale_convert hs hy.le).trans
  have hi := inflation_pos D
  convert (mul_le_mul_of_nonneg_right
    (show inflation D ≤ (1+inflation D)*2 by linarith)
    (show 0 ≤ A.Y*Band.densityScale n by positivity)) using 1
  · ring
  field_simp

lemma flat_main {w : ℝ} (hu : ∀ S ∈ Band.slots D n, unitWeight (W S) S = w) (t : ℝ) :
    main W D n t = w * Band.mass D n t := by
  unfold main Band.mass
  rw [mul_sum]
  exact sum_congr rfl fun S hs => by rw [hu S hs]

lemma flat_balance {w B : ℝ} (hd : 0 ≤ D) (hc : 0 < c) (hw : 0 < w)
    (hu : ∀ S ∈ Band.slots D n, unitWeight (W S) S = w)
    (h : Band.Bounds D c B t n) : Balanced W D c n t := by
  have hz := Band.size_pos n
  apply balance (z := w*Band.size n) hd hc (by positivity)
  · rw [flat_main hu,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.lower hw.le
  intro S hs
  rw [hu S hs]
  exact le_mul_of_one_le_left (by positivity) (by linarith [inflation_pos D])

end Starts

end
end Collatz.B2
