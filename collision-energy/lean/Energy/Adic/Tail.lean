module

public import Energy.Adic.Haar
public import Energy.Tail.Limits

@[expose] public section

/-! The capped second moment of the limiting density on ℤ₃. -/

namespace Energy.Adic
open MeasureTheory Filter Topology Real Height
noncomputable section

def clipped (t : ℝ) : ℝ := ∫ z, capped t (density z) ∂haar

lemma capped_ct (t : ℝ) : Continuous (capped t) :=
  (continuous_id.pow 2).min continuous_const

lemma capped_bound (t x : ℝ) : ‖capped t x‖ ≤ t^2 := by
  rw [capped,Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
  exact min_le_right _ _

lemma capped_int (t : ℝ) : Integrable (fun z => capped t (density z)) haar := by
  apply (integrable_const (t^2)).mono
    ((capped_ct t).measurable.comp density_measurable).aestronglyMeasurable
  exact Eventually.of_forall fun z => (capped_bound _ _).trans (by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])

theorem fixed_eq (hm : Mixing) (x : ℝ) : fixed x = clipped (exp x) := by
  apply tendsto_nhds_unique (fixed_limit hm x)
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n z => capped (exp x) (layer n z)) (f := fun z => capped (exp x) (density z))
    (μ := haar) (fun _ => (exp x)^2)
    (fun n => ((capped_ct _).comp (layer_ct n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => capped_bound _ _)
    ((layer_limit hm).mono fun z hz => ((capped_ct _).tendsto _).comp hz)
  exact ht.congr (fun n =>
    integral_read n (fun i => capped (exp x) (rho n i)))

theorem clipped_limit (hm : Mixing) :
    Tendsto (fun t => clipped t - 2*kappa*log t) atTop (𝓝 finitePart) := by
  apply ((constant_limit hm (pairMoment_of_mixing hm)).comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply,Height.residual,fixed_eq hm,Real.exp_log ht,kappa]
  ring

end
end Energy.Adic

/-! The strict Haar tail. No continuity assumption on the distribution function is used. -/

namespace Energy.Adic
open MeasureTheory Filter Topology Real Height
noncomputable section

def upper (t : ℝ) : ℝ := haar.real {x | t < density x}

lemma cut_measurable (t : ℝ) : MeasurableSet {x | t < density x} :=
  measurableSet_lt measurable_const density_measurable

lemma flag_int (t : ℝ) :
    Integrable (fun x => if t < density x then (1:ℝ) else 0) haar := by
  apply ((integrable_const (μ := haar) (1:ℝ)).indicator (cut_measurable t)).congr
  exact Eventually.of_forall (fun x => by simp [Set.indicator])

lemma upper_eq (t : ℝ) :
    upper t = ∫ x, (if t < density x then (1:ℝ) else 0) ∂haar := by
  simpa [upper,Set.indicator] using
    (integral_indicator_one (μ := haar) (cut_measurable t)).symm

lemma clipped_diff (hm : Mixing) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (v^2-u^2)*upper v ≤ clipped v - clipped u ∧
    clipped v - clipped u ≤ (v^2-u^2)*upper u := by
  rw [upper_eq,upper_eq,clipped,clipped,← integral_sub (capped_int _) (capped_int _),
    ← integral_const_mul,← integral_const_mul]
  have hi := (capped_int v).sub (capped_int u)
  constructor
  · exact integral_mono_ae ((flag_int v).const_mul _) hi
      ((density_nonneg hm).mono fun _ h => (layer_step h hu hv).1)
  exact integral_mono_ae hi ((flag_int u).const_mul _)
    ((density_nonneg hm).mono fun _ h => (layer_step h hu hv).2)

lemma fixed_squeeze (hm : Mixing) (x : ℝ) {h : ℝ} (hp : 0 < h) :
    (1-exp (-(2*h)))*((exp x)^2 * upper (exp x)) ≤ fixed x - fixed (x-h) ∧
    fixed (x+h) - fixed x ≤ (exp (2*h)-1)*((exp x)^2 * upper (exp x)) := by
  simp only [fixed_eq hm]
  have h1 := (clipped_diff hm (exp_pos (x-h)).le
    (Real.exp_le_exp.mpr (sub_le_self x hp.le))).1
  have h2 := (clipped_diff hm (exp_pos x).le
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hp.le))).2
  constructor
  · apply le_trans _ h1
    rw [Real.exp_sub,Real.exp_neg,show (2:ℝ)*h=h+h by ring,Real.exp_add]
    exact le_of_eq (by field_simp)
  apply h2.trans
  rw [Real.exp_add,show (2:ℝ)*h=h+h by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem haar_tail (hm : Mixing) :
    Tendsto (fun t => t^2 * upper t) atTop (𝓝 kappa) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨h,hp,h1,h2⟩ := squeeze_width he
  have hf := fixed_difference hm (pairMoment_of_mixing hm) h
  have hg := hf.comp (shift_top (-h))
  have hL : 0 < exp (2*h)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hR : 0 < 1-exp (-(2*h)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity)))
  filter_upwards [eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (hf.eventually_const_lt h1),
    Real.tendsto_log_atTop.eventually (hg.eventually_lt_const h2)] with t ht hx hy
  change shiftDiff h fixed (log t-h) < _ at hy
  rw [shiftDiff,sub_add_cancel] at hy
  obtain ⟨hu,hv⟩ := fixed_squeeze hm (log t) hp
  rw [Real.exp_log ht] at hu hv
  have hu' := lt_of_mul_lt_mul_left (hu.trans_lt hy) hR.le
  have hv' := lt_of_mul_lt_mul_left (hx.trans_le hv) hL.le
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

end
end Energy.Adic

/-! The finite part for hard truncation differs from the capped one
by exactly the critical tail constant. -/

namespace Energy.Adic
open MeasureTheory Filter Topology Height
noncomputable section

def hard (t : ℝ) : ℝ := ∫ z in {z | density z ≤ t}, density z ^ 2 ∂haar

lemma hard_eq (hm : Mixing) {t : ℝ} (ht : 0 ≤ t) :
    hard t = clipped t - t^2*upper t := by
  have hs : MeasurableSet {z | density z ≤ t} :=
    measurableSet_le density_measurable measurable_const
  rw [hard,← integral_indicator hs,clipped,upper_eq,← integral_const_mul,
    ← integral_sub (capped_int t) ((flag_int t).const_mul _)]
  apply integral_congr_ae
  filter_upwards [density_nonneg hm] with z hz
  change 0 ≤ density z at hz
  by_cases h : t < density z
  · rw [Set.indicator_of_notMem (by exact not_le.mpr h),ite_eq_left h,capped,
      min_eq_right (pow_le_pow_left₀ ht h.le _)]
    ring
  rw [Set.indicator_of_mem (le_of_not_gt h),ite_eq_right h,capped,
    min_eq_left (pow_le_pow_left₀ hz (le_of_not_gt h) _)]
  ring

theorem hard_limit (hm : Mixing) :
    Tendsto (fun t => hard t - 2*kappa*Real.log t) atTop (𝓝 (finitePart-kappa)) := by
  apply ((clipped_limit hm).sub (haar_tail hm)).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hard_eq hm ht]
  ring

end
end Energy.Adic
