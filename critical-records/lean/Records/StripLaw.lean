module

public import Records.Weighted

/-! Summable errors for the dyadic shells. The auxiliary cost used in the integer law also controls the total over durations. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

lemma mean_nn (n S : ℕ) : 0 ≤ mean n S := div_nonneg (total_nn _ _) (N_real _).le

theorem Strip.estimate (s : Strip D v n S L) (h : Ready α D v δ u c B C n) :
    |stripValue n S L-log 2*mean n S| ≤
    err n*(log 2*mean n S) + 6*errorUnit C n S := by
  have ha := s.weighted h
  have hb := strip_error h.valid.hn s.pos S
  have hl : (1:ℝ) ≤ L := by exact_mod_cast s.pos
  have hx := mul_le_mul_of_nonneg_left (abs_le.mp ha).2
    (show 0 ≤ 1/(L:ℝ) by positivity)
  have hy := mul_le_mul_of_nonneg_right s.small (mul_nonneg log2.le (mean_nn n S))
  have hz := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le one_pos hl)
    (error_nn h.hC.le n S)
  apply (abs_sub_le (stripValue n S L) (Energy.weighted n S L) _).trans
  simp only [div_one] at hz
  rw [mul_sub] at hx
  linarith only [ha,hb,hx,hy,hz]

lemma error_sum (h : Ready α D v δ u c B C n) (hu : 0 < u) :
    ∑ S ∈ Band.slots D n, errorUnit C n S ≤
    (C*ratio D c/u)*coefficient D n*err n := by
  have hh := (fixed_balance (A := blank 0 1) h.hd h.hc one_pos (h.band u le_rfl)).bound
  rw [fixed_main,blank_price,show (blank 0 1).Y = 1 from rfl,show (N 0:ℝ)=1 by simp [N],
    div_one,one_mul] at hh
  have hl := coefficient_lo h.valid.hn hu.le D
  have h₁ := ratio_pos h.hd h.hc
  have h₂ := h.hC
  apply le_trans (b := C * Starts.cost (fun _ => blank 0 1) D n * err n)
  · rw [Starts.cost,mul_sum,sum_mul]
    exact sum_le_sum fun S _ => le_of_eq (by rw [errorUnit,blank_weight]; ring)
  apply mul_le_mul_of_nonneg_right _ (err_nonneg _)
  apply (mul_le_mul_of_nonneg_left hh h₂.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact le_of_eq (by field_simp)

def budgetC (C D c u : ℝ) := log 2+6*(C*ratio D c/u)

lemma budgetC_pos (hd : 0 ≤ D) (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) :
    0 < budgetC C D c u := by
  have := log2
  have := ratio_pos hd hc
  unfold budgetC; positivity

theorem strip_sum {F : ℕ → ℕ} (h : Ready α D v δ u c B C n) (hu : 0 < u)
    (hs : ∀ S ∈ Band.slots D n, Strip D v n S (F S)) :
    |(∑ S ∈ Band.slots D n, stripValue n S (F S)) - log 2 * coefficient D n| ≤
      budgetC C D c u * coefficient D n * err n := by
  rw [coefficient,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun S hS => (hs S hS).estimate h)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← coefficient]
  unfold budgetC
  linarith only [error_sum h hu]

end Energy

end
end Collatz.B2
