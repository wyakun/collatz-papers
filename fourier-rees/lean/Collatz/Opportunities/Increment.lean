module

public import Collatz.Opportunities.Constants

/-!
# Even representatives give negative exponential drift
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Rees Precision

def changeAt (t : ℝ) (i l : ℕ) (w : Bits 30) :=
  t * (x (i-(letter w 0).toNat) (l+1) - x i l)

def driftMean (p t : ℝ) (i l : ℕ) := E p (fun w => exp (changeAt t i l w))

variable {p t : ℝ} {i l : ℕ}

lemma change_bounds (ht : 0 ≤ t) (i l : ℕ) (w : Bits 30) :
    -t ≤ changeAt t i l w ∧ changeAt t i l w ≤ t := by
  unfold changeAt
  have hu := x_bounds (i-(letter w 0).toNat) (l+1)
  have hv := x_bounds i l
  exact ⟨by nlinarith [hu.1,hv.2],by nlinarith [hu.2,hv.1]⟩

lemma drift_zero (p : ℝ) (i l : ℕ) : driftMean p 0 i l = 1 := by
  simp [driftMean,changeAt]

lemma drift_end (p t : ℝ) (hi : ¬29 ≤ i) (l : ℕ) : driftMean p t i l = 1 := by
  have hh (w : Bits 30) : ¬29 ≤ i-(letter w 0).toNat := by omega
  simp [driftMean,changeAt,x,hi,hh]

lemma drift_upper (hp : Bias p) (ht : 0 ≤ t) (hu : t ≤ 1/16) (i l : ℕ) :
    driftMean p t i l ≤ 1 + 2*t := by
  apply le_trans _ (show exp t ≤ 1+2*t from
    (exp_upper ht (by linarith)).trans (by linarith))
  rw [driftMean,← E_const (n := 30) p (exp t)]
  exact E_mono hp fun w => exp_le_exp.mpr (change_bounds ht i l w).2

lemma drift_mix (p t : ℝ) (i l : ℕ) : driftMean p t i l =
    p * exp (t * (x (i-1) (l+1) - x i l)) +
    (1-p) * exp (t * (x i (l+1) - x i l)) := by
  rw [driftMean,E_step (n := 29)]
  simp [changeAt,letter,startBit]

theorem drift_even (hp : Bias p) (hs : p ≤ 1/4) (ht : 0 ≤ t) (hu : t ≤ 1/16)
    (he : (2:ℤ) ∣ deltaW i l) :
    driftMean p t i l ≤ 1 - t*x i l / 8 := by
  let y := t*x i l/2
  have hb := x_bounds i l
  have hy : 0 ≤ y := div_nonneg (mul_nonneg ht hb.1) (by norm_num)
  have hs' : y ≤ 1/5 := by unfold y; nlinarith [hb.1,hb.2]
  have h₁ : exp (t * (x (i-1) (l+1) - x i l)) ≤ 1 + 5*y/4 := by
    apply le_trans _ (exp_upper hy hs')
    apply exp_le_exp.mpr
    unfold y
    nlinarith only [mul_le_mul_of_nonneg_left (triple_step he) ht]
  have h₀ : exp (t * (x i (l+1) - x i l)) ≤ 1 - 3*y/4 := by
    apply le_trans _ (exp_lower hy hs')
    apply exp_le_exp.mpr
    unfold y
    nlinarith only [mul_le_mul_of_nonneg_left (half_step he) ht]
  rw [drift_mix]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.1.le)
    (mul_le_mul_of_nonneg_left h₀ hp.compl.1.le))
  have hh := mul_le_mul_of_nonneg_right hs hy
  unfold y at hh ⊢
  linarith only [hh]

end

end Collatz.Opportunities
