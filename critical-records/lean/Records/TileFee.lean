module

public import Records.TileCuts

/-! Summation over a real translated interval. The rounding error is charged even to full slices, so there is no exceptional case when both ends lie in a single slice. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow
variable {S n p : ℕ} {A : Request} {α D c : ℝ}

lemma weight_sum (h : A.Valid α D n) (S p : ℕ) :
    A.price p * (∑ j ∈ A.parts S, A.weight S p j) = A.Y / N S := by
  have hh : 0 ≤ A.left S := div_nonneg h.hz (N_real _).le
  unfold Request.weight Request.part Request.parts
  rw [← sum_div,mul_div_cancel₀ _ (A.price_pos p).ne',span_sum hh (h.ordered S)]
  rw [Request.left,Request.right]
  ring

lemma tile_count (h : A.Valid α D n) (S : ℕ) :
    ((A.parts S).card:ℝ) ≤ A.Y/N S + 2 := by
  apply (pieces (div_nonneg h.hz (N_real S).le) (h.ordered S)).trans
  exact le_of_eq (by unfold Request.right; ring)

def inflation (D : ℝ) := exp (D*log 2)
def losses (D : ℝ) := 8*(1+2*inflation D)

lemma inflation_pos (D : ℝ) : 0 < inflation D := exp_pos _
lemma losses_pos (D : ℝ) : 0 < losses D := by
  have := inflation_pos D
  unfold losses; positivity

lemma band_ratio (hs : S ∈ Band.slots D n) :
    (N S:ℝ) ≤ inflation D * 3^n ∧ (3:ℝ)^n ≤ inflation D * N S := by
  have hh := duration_log (Band.in_slots.mp hs)
  simp only [inflation,N,Nat.cast_pow,Nat.cast_ofNat]
  have ht : (2:ℝ)^S = exp (S*log 2) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have hu : (3:ℝ)^n = exp (n*log 3) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3)]
  rw [ht,hu,← exp_add,← exp_add,exp_le_exp,exp_le_exp]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

lemma total_fee (h : A.Valid α D n) (hn : 0 < n) (hx : 1 ≤ Scale.x n)
    (hs : S ∈ Band.slots D n) (hf : fee c n*A.price p ≤ Scale.unit n)
    (he : fee c n*A.price p*3^n ≤ Scale.unit n*A.Y) :
    A.price p * ((A.parts S).card * fee c n) ≤ losses D * (A.Y/N S) * err n := by
  have hh := A.price_pos p
  have ht := fee_pos c n
  have hy := h.hy
  have hu := inflation_pos D
  have hN := N_real S
  have h₀ := fee_rate hn hx
  have hb : fee c n * A.price p ≤ inflation D * (8*err n) * (A.Y/N S) := by
    rw [← mul_div_assoc,le_div_iff₀ hN]
    apply (mul_le_mul_of_nonneg_left (band_ratio hs).1 (by positivity :
      0 ≤ fee c n*A.price p)).trans
    have hp := he.trans (mul_le_mul_of_nonneg_right h₀ hy.le)
    linarith only [mul_le_mul_of_nonneg_left hp hu.le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tile_count h S)
    ht.le) hh.le).trans
  unfold losses
  linarith only [hb,mul_le_mul_of_nonneg_right (hf.trans h₀)
    (div_nonneg hy.le hN.le)]

lemma scale_convert (hs : S ∈ Band.slots D n) (hy : 0 ≤ A.Y) :
    A.Y/N S * Band.size n ≤ inflation D * A.Y * Band.densityScale n := by
  rw [Band.densityScale,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_div_iff₀ (N_real _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (band_ratio hs).2
    (mul_nonneg hy (Band.size_pos n).le)]

end Starts

end
end Collatz.B2
