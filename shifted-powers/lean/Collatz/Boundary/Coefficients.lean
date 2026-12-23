module

public import Collatz.Boundary.Main

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}


lemma fair_bounds (hd : 2 ≤ d) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ j : ℕ,
      l ≤ ‖fairSeries (point d j)‖ ∧ ‖fairSeries (point d j)‖ ≤ u := by
  let S := {z : ℂ | ‖z‖ ≤ exp (rate d)}
  have hs : IsCompact S := by simpa [Metric.closedBall,dist_zero_right,S] using
    (isCompact_closedBall (0:ℂ) (exp (rate d)))
  have hz : (0:ℂ) ∈ S := by simp [S,(exp_pos _).le]
  have hc : ContinuousOn fairSeries S := by
    have hp : ‖(exp (rate d):ℂ)‖ = exp (rate d) := Complex.norm_of_nonneg (exp_pos _).le
    apply continuousOn_tsum (f := fun (n : ℕ) (v : ℂ) => (positiveMass (1/2) n:ℂ)*v^n)
      (fun _ => by fun_prop) (fair_summable hd hp.le)
    intro n v hv
    rw [norm_mul,norm_mul,norm_pow,norm_pow,hp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (_root_.norm_nonneg _) hv _) (_root_.norm_nonneg _)
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn ⟨0,hz⟩ hc.norm
  obtain ⟨y,hy,hmax⟩ := hs.exists_isMaxOn ⟨0,hz⟩ hc.norm
  exact ⟨_,_,norm_pos_iff.mpr (fair_ne_zero hd hx),norm_pos_iff.mpr (fair_ne_zero hd hy),
    fun j => ⟨hmin (show point d j ∈ S from (norm_point d j).le),
      hmax (show point d j ∈ S from (norm_point d j).le)⟩⟩

lemma exponent_bounds (hq : Tilt q) (j : ℕ) :
    let L := |log (Z q)|
    ‖exponent q j‖ ≤ (L+2*π)*(1+j) ∧
    1+(j:ℝ) ≤ ((1/L)+(1/(2*π)))*‖exponent q j‖ := by
  have hl := abs_pos.mpr (log_neg hq.odds.1 hq.odds.2).ne
  have hp : 0 < 2*π := by positivity
  dsimp only
  constructor
  · refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,freq,norm_neg,norm_mul,Complex.norm_natCast,
      Complex.norm_I,mul_one,Complex.norm_of_nonneg pi_pos.le]
    norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  · have hr := Complex.abs_re_le_norm (exponent q j)
    have hi := Complex.abs_im_le_norm (exponent q j)
    simp only [exponent,Complex.add_re,Complex.ofReal_re,re_freq,add_zero] at hr
    rw [show (exponent q j).im = -(j* (2*π)) by simp [exponent,freq],
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*(2*π))] at hi
    rw [add_mul,one_div,one_div]
    exact add_le_add ((le_inv_mul_iff₀ hl).mpr (by rw [mul_one]; exact hr))
      ((le_inv_mul_iff₀ hp).mpr (by rwa [mul_comm]))

theorem coefficient_order (hd : 2 ≤ d) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ j : ℕ,
      l/(1+j) ≤ ‖transform d j‖ ∧ ‖transform d j‖ ≤ u/(1+j) := by
  obtain ⟨l,u,hl,hu,h⟩ := fair_bounds hd
  let L := |log (Z (bias d))|
  have ht := bias_tilt hd
  have hp := mul_pos (factorL_pos hd) (anchor_pos hd)
  let A := factorL d * anchor d
  have hA : 0 < A := hp
  have hL : 0 < L := abs_pos.mpr (log_neg ht.odds.1 ht.odds.2).ne
  let U := (1/L)+(1/(2*π))
  have hU : 0 < U := by unfold U; positivity
  refine ⟨A*l/(L+2*π), A*u*U, by positivity,by positivity,fun j => ?_⟩
  rw [transform_eq hd,norm_mul,Complex.norm_of_nonneg hp.le,norm_div,norm_neg,← mul_div_assoc]
  have he := norm_pos_iff.mpr (exponent_ne ht j)
  obtain ⟨ha,hb⟩ := exponent_bounds ht j
  constructor
  · rw [div_div]
    exact div_le_div₀ (mul_pos hp (hl.trans_le (h j).1)).le
      (mul_le_mul_of_nonneg_left (h j).1 hp.le) he ha
  · apply (div_le_div_iff₀ he (by positivity : (0:ℝ) < 1+j)).mpr
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (h j).2 hp.le) hb
      (by positivity) (mul_pos hp hu).le).trans_eq ?_
    exact (mul_assoc _ _ _).symm

end

end Collatz.Boundary
