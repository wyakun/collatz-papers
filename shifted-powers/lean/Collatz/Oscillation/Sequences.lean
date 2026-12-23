module

public import Collatz.Oscillation.Curve

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

open HigherProfile (coeff coeff_pos rescale rescale_pos)

variable {d n : ℕ} {q v : ℝ}

def scaleP (d t : ℕ) :=
  if d = 2 then √(t:ℝ)^3 * time t else rescale d t

def scaleH (d t : ℕ) :=
  if d = 2 then √(t:ℝ) * time t else rescale d t

def scaled (d t : ℕ) := scaleP d t * survival d t

def ratio (d t : ℕ) :=
  if d = 2 then (t:ℝ) * survival d t / endpoint d t else survival d t / endpoint d t

def highCurve (d : ℕ) (v : ℝ) := factorL d / factorA d * Z (bias d)^v

lemma highCurve_pos (hd : 2 ≤ d) (v : ℝ) : 0 < highCurve d v :=
  mul_pos (div_pos (factorL_pos hd) (factorA_pos hd))
    (rpow_pos_of_pos (bias_tilt hd).odds.1 _)

lemma scaled_survival (hd : 2 ≤ d) :
    Tendsto (fun t => scaled d t - profile d (phase t)) atTop (𝓝 0) := by
  rcases hd.eq_or_lt with rfl|h
  · apply survival_total.congr'
    filter_upwards with t
    rw [profile_formula le_rfl (phase_pos t) (phase_lt t)]
    simp only [cdf,bias,factorL,scaled,scaleP,ite_true,mul_assoc]
  apply (HigherProfile.survival_profile h).congr'
  filter_upwards with t
  rw [profile_formula h.le (phase_pos t) (phase_lt t)]
  simp only [cdf,bias,factorL,scaled,scaleP,ite_eq_right h.ne']

lemma scaled_endpoint (hd : 2 ≤ d) :
    Tendsto (fun t => scaleH d t * endpoint d t - highCurve d (phase t)) atTop (𝓝 0) := by
  rcases hd.eq_or_lt with rfl|h
  · apply endpoint_total.congr'
    filter_upwards with t
    simp only [highCurve,factorA,factorL,bias,ite_true,scaleH,mul_assoc]
    have ha := A₂_pos
    have hz := tilt_slope.odds.compl.1
    have hr := geometric_square.compl.1
    field_simp
  apply (HigherProfile.endpoint_profile h).congr'
  filter_upwards with t
  simp only [highCurve,factorA,factorL,bias,ite_eq_right h.ne',scaleH]
  ring

lemma scaled_ratio (d : ℕ) {t : ℕ} (ht : 0 < t) :
    ratio d t = scaled d t / (scaleH d t * endpoint d t) := by
  have hn : (0:ℝ) < t := by positivity
  unfold ratio scaled scaleP scaleH
  split
  · rw [pow_succ,sq_sqrt hn.le]
    have hp : 0 < time t := exp_pos _
    field_simp
  have hp := rescale_pos d t
  field_simp

lemma scaleH_floor (hd : 2 ≤ d) :
    ∃ c > 0, ∀ᶠ t in atTop, c ≤ scaleH d t * endpoint d t := by
  have hp := div_pos (factorL_pos hd) (factorA_pos hd)
  have hh := half_pos (mul_pos hp (bias_tilt hd).odds.1)
  refine ⟨_,hh,?_⟩
  filter_upwards [(scaled_endpoint hd).eventually (Ioi_mem_nhds (neg_lt_zero.mpr hh))] with t ht
  have h := mul_le_mul_of_nonneg_left (cyclic_bound (bias_tilt hd) t).1 hp.le
  change -(factorL d / factorA d * Z (bias d) / 2) <
    scaleH d t * endpoint d t - factorL d / factorA d * Z (bias d) ^ phase t at ht
  linarith

theorem ratio_limit (hd : 2 ≤ d) :
    Tendsto (fun t => ratio d t - curve d (phase t)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hl⟩ := scaleH_floor hd
  have hb : ∀ᶠ t : ℕ in atTop, |curve d (phase t)| ≤ ceiling d :=
    Eventually.of_forall fun t => by
      rw [abs_of_pos (curve_pos hd _)]
      exact (curve_bounds hd _).2
  have hu : ∀ᶠ t in atTop, |(scaleH d t * endpoint d t)⁻¹| ≤ c⁻¹ := by
    filter_upwards [hl] with t ht
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le ht))]
    exact (inv_le_inv₀ (hc.trans_le ht) hc).mpr ht
  have hh := (scaled_survival hd).sub (mul_bounded (scaled_endpoint hd) hb)
  rw [sub_zero] at hh
  apply (mul_bounded hh hu).congr'
  filter_upwards [hl,eventually_gt_atTop 0] with t ht ht'
  have he := (hc.trans_le ht).ne'
  have hs := left_ne_zero_of_mul he
  have hy := right_ne_zero_of_mul he
  rw [scaled_ratio d ht']
  change (scaled d t - highCurve d (phase t) * curve d (phase t) -
      (scaleH d t * endpoint d t - highCurve d (phase t)) * curve d (phase t)) * _ = _
  field_simp
  ring

theorem phase_approx (hd : 2 ≤ d) :
    Tendsto (fun t => scaled d t - profile d (phase t)) atTop (𝓝 0) ∧
    Tendsto (fun t => ratio d t - curve d (phase t)) atTop (𝓝 0) :=
  ⟨scaled_survival hd,ratio_limit hd⟩

end

end Collatz.Oscillation
