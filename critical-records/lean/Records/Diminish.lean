module

public import Records.IntegerLaw

/-! Deterministic descent on a band, outside three explicitly counted exceptions. All values are divided by the original start. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {P : Finset ℕ} {n m k j X : ℕ} {R z δ t H : ℝ}
variable {D a b η : ℝ}

def dropSpeed (b : ℝ) := b*log 2-log 3

lemma ratio_bound {s : ℕ} (hs : b*j ≤ s) :
    (3:ℝ)^j/2^s ≤ exp (-dropSpeed b*j) := by
  have h₁ : (3:ℝ)^j = exp (j*log 3) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3)]
  have h₂ : (2:ℝ)^s = exp (s*log 2) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  rw [h₁,h₂,← exp_sub,exp_le_exp,dropSpeed]
  linarith only [mul_le_mul_of_nonneg_right hs log2.le]

lemma ratio_intercept (hb : b < 2) (j : ℕ) :
    (3/2:ℝ)^j ≤ exp (-dropSpeed b*j) * N j := by
  have hs : b*j ≤ (↑(j+j:ℕ):ℝ) := by push_cast; nlinarith
  have he := mul_le_mul_of_nonneg_right (ratio_bound hs) (N_real j).le
  apply le_trans _ he
  rw [N,Nat.cast_pow,Nat.cast_ofNat,pow_add,div_pow]
  exact le_of_eq (by field_simp)

lemma band_start (hx : X%2=1) (hs : time n X ∈ Band.slots D n)
    (hi : intercept n X ≤ X) : (U^[n] X:ℝ) ≤ (inflation D+1)*X := by
  have hg : growth n X ≤ inflation D := by
    rw [actual_growth hx]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using (band_ratio hs).2
  rw [(path_actual hx n).affine]
  linarith only [hi,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) X)]

lemma drop_bound (hx : X%2=1) (hs : time n X ∈ Band.slots D n)
    (hX : N j ≤ X) (hi : intercept n X ≤ N j)
    (hb : b < 2) (ht : b*j ≤ (time j (U^[n] X):ℝ)) :
    (U^[n+j] X:ℝ) ≤ (inflation D+2) * exp (-dropSpeed b*j) * X := by
  have hy := odd_iter hx n
  have hh : (N j:ℝ) ≤ X := Nat.cast_le.mpr hX
  have he := band_start hx hs (hi.trans hh)
  have hg : growth j (U^[n] X) ≤ exp (-dropSpeed b*j) := by
    rw [actual_growth hy]
    exact ratio_bound ht
  have hh' := mul_le_mul_of_nonneg_left hh (exp_pos (-dropSpeed b*j)).le
  rw [Nat.add_comm,iterate_add_apply,(path_actual hy j).affine]
  linarith only [mul_le_mul hg he (Nat.cast_nonneg _) (exp_pos _).le,hh',
    (intercept_bounds hy j).2,ratio_intercept hb j]

def fail (η : ℝ) (n j X : ℕ) : Prop :=
  (2:ℝ)^(-η*j)*X ≤ U^[n+j] X

lemma if_fail (hx : X%2=1) (hs : time n X ∈ Band.slots D n)
    (hX : N j ≤ X) (hi : intercept n X ≤ N j)
    (hb : b < 2) (ht : b*j ≤ (time j (U^[n] X):ℝ)) (hf : fail η n j X) :
    1 ≤ (inflation D+2) * exp (-(dropSpeed b-η*log 2)*j) := by
  have hp : 0 < (X:ℝ) := (N_real j).trans_le (Nat.cast_le.mpr hX)
  have he := (mul_le_mul_iff_left₀ hp).mp (hf.trans (drop_bound hx hs hX hi hb ht))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at he
  have hl := mul_le_mul_of_nonneg_right he (exp_pos (-(log 2*(-η*j)))).le
  rw [← exp_add,add_neg_cancel,exp_zero,mul_assoc,← exp_add] at hl
  exact hl.trans (le_of_eq (by ring_nf))

end Starts

end
end Collatz.B2
