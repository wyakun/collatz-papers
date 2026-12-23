module

public import Collatz.Oscillation.Averages
public import Collatz.Oscillation.Sequences
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d i : ℕ}

lemma jumps_pos (hd : 2 ≤ d) (i : ℕ) : 0 < jumps d i := jump_pos hd _

lemma jumps_nn (hd : 2 ≤ d) (i : ℕ) : 0 ≤ jumps d i := (jumps_pos hd _).le

def term (d i : ℕ) (x : ℝ) := if tau i < x then jumps d i else 0

lemma term_sum (hd : 2 ≤ d) (x : ℝ) : Summable fun i => term d i x :=
  step_sum (jumps_sum hd) (jumps_nn hd) _

lemma term_bound (hd : 2 ≤ d) (i : ℕ) (x : ℝ) : ‖term d i x‖ ≤ jumps d i := by
  unfold term
  split <;> simp [abs_of_pos (jumps_pos hd i),jumps_nn hd i]

lemma curve_mono (hd : 2 ≤ d) : Monotone (curve d) := by
  intro x y h
  refine add_le_add le_rfl ((term_sum hd x).tsum_le_tsum ?_ (term_sum hd y))
  intro j
  unfold term
  split_ifs <;> first | exact le_rfl | exact jumps_nn hd _ | linarith

lemma curve_left (hd : 2 ≤ d) (x : ℝ) : Tendsto (curve d) (𝓝[≤] x) (𝓝 (curve d x)) := by
  apply Tendsto.const_add
  refine tendsto_tsum_of_dominated_convergence (f := fun y i => term d i y)
    (jumps_sum hd) ?_ (Eventually.of_forall fun y i => term_bound hd i y)
  intro i
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge (tau i) x with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
    simp only [term,ite_eq_left h,ite_eq_left (show tau i < y from hy)]
  filter_upwards [self_mem_nhdsWithin] with y hy
  have he : y ≤ x := hy
  simp only [term,ite_eq_right (not_lt.mpr h),ite_eq_right (not_lt.mpr (he.trans h))]

theorem curve_right (hd : 2 ≤ d) (i : ℕ) :
    Tendsto (curve d) (𝓝[>] tau i) (𝓝 (curve d (tau i) + jumps d i)) := by
  have h₀ : Summable fun j => if j = i then jumps d j else 0 := by
    apply (jumps_sum hd).of_nonneg_of_le <;> intro j <;> split <;> simp [jumps_nn hd _]
  have he : curve d (tau i) + jumps d i =
      base d + ∑' j, (term d j (tau i) + if j = i then jumps d j else 0) := by
    rw [(term_sum hd _).tsum_add h₀,tsum_ite_eq,← add_assoc]; rfl
  rw [he]
  apply Tendsto.const_add
  refine tendsto_tsum_of_dominated_convergence (f := fun y j => term d j y)
    (jumps_sum hd) ?_ (Eventually.of_forall fun y j => term_bound hd j y)
  intro j
  apply tendsto_const_nhds.congr'
  rcases lt_trichotomy (tau j) (tau i) with h|h|h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have h' := h.trans (show tau i < y from hy)
    simp [term,h,h',show j ≠ i from fun e => h.ne (congrArg tau e)]
  · obtain rfl := tau_injective h
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [term,show tau j < y from hy]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
  simp [term,not_lt.mpr h.le,not_lt.mpr (show y < tau j from hy).le,
    show j ≠ i from fun e => h.ne (congrArg tau e.symm)]

theorem gap_le (hd : 2 ≤ d) (h : tau i < x) :
    curve d (tau i) + jumps d i ≤ curve d x := by
  apply le_of_tendsto (curve_right hd i)
  filter_upwards [Ioo_mem_nhdsGT h] with y hy
  exact curve_mono hd hy.2.le

theorem curve_strict (hd : 2 ≤ d) : StrictMonoOn (curve d) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy h
  obtain ⟨i,hi,hj⟩ := tau_dense hx.1 hy.2 h
  exact (curve_mono hd hi.le).trans_lt
    ((lt_add_of_pos_right _ (jumps_pos hd _)).trans_le (gap_le hd hj))

lemma curve_zero (d : ℕ) : curve d 0 = base d := by
  simp [curve,step,fun i => not_lt.mpr (tau_mem i).1.le]

lemma curve_one (d : ℕ) : curve d 1 = ceiling d := by
  simp [curve,step,ceiling,fun i => (tau_mem i).2]

lemma curve_continuous (hd : 2 ≤ d) (hx : x ∉ Set.range tau) :
    ContinuousAt (curve d) x := by
  unfold ContinuousAt
  apply Tendsto.const_add
  refine tendsto_tsum_of_dominated_convergence (f := fun y i => term d i y)
    (jumps_sum hd) ?_ (Eventually.of_forall fun y i => term_bound hd i y)
  intro i
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne (show tau i ≠ x from fun h => hx ⟨_,h⟩) with h|h
  · filter_upwards [Ioi_mem_nhds h] with y hy
    simp only [term,ite_eq_left h,ite_eq_left (show tau i < y from hy)]
  filter_upwards [Iio_mem_nhds h] with y hy
  simp only [term,ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_lt.mpr (show y < tau i from hy).le)]

lemma curve_ae (hd : 2 ≤ d) : ∀ᵐ x ∂uniformLaw, ContinuousAt (curve d) x := by
  rw [ae_iff]
  exact (curve_mono hd).countable_not_continuousAt.measure_zero _

theorem jump_total (hd : 2 ≤ d) :
    Tendsto (curve d) (𝓝[>] 0) (𝓝 (base d)) ∧
    Tendsto (curve d) (𝓝[<] 1) (𝓝 (ceiling d)) ∧
    ceiling d - base d = ∑' i, jumps d i := by
  refine ⟨?_,?_,by simp [ceiling]⟩
  · rw [← curve_zero]
    exact (curve_continuous hd (by rintro ⟨i,h⟩; exact (tau_mem i).1.ne h.symm)).continuousWithinAt
  rw [← curve_one]
  exact (curve_left hd 1).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)

lemma highCurve_continuous (hd : 2 ≤ d) : Continuous (highCurve d) := by
  have hp := (bias_tilt hd).odds.1
  unfold highCurve
  exact continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hp.ne'))

lemma profile_left (hd : 2 ≤ d) (x : ℝ) :
    Tendsto (profile d) (𝓝[≤] x) (𝓝 (profile d x)) :=
  ((highCurve_continuous hd).continuousWithinAt.tendsto).mul (curve_left hd x)

lemma profile_right (hd : 2 ≤ d) (i : ℕ) :
    Tendsto (profile d) (𝓝[>] tau i)
      (𝓝 (profile d (tau i) + highCurve d (tau i)*jumps d i)) := by
  have he : profile d (tau i) + highCurve d (tau i)*jumps d i =
      highCurve d (tau i) * (curve d (tau i) + jumps d i) := (mul_add _ _ _).symm
  rw [he]
  exact ((highCurve_continuous hd).continuousWithinAt.tendsto).mul (curve_right hd i)

theorem profile_averaged (hd : 2 ≤ d) : Averaged (profile d) := by
  apply averaged (M := factorL d / factorA d * ceiling d)
  · intro x hx
    have h : 0 < profile d x := mul_pos (highCurve_pos hd _) (curve_pos hd _)
    rw [abs_of_pos h]
    exact (profile_bounds hd hx.1 hx.2.le).2
  exact (curve_ae hd).mono fun x hx => (highCurve_continuous hd).continuousAt.mul hx

theorem unweighted (hd : 2 ≤ d) (v : ℝ) :
    Z (bias d)^(-v) * profile d v = factorL d / factorA d * curve d v := by
  rw [rpow_neg (bias_tilt hd).odds.1.le,profile]
  have h := rpow_pos_of_pos (bias_tilt hd).odds.1 v
  field_simp

theorem unweighted_jump (hd : 2 ≤ d) (i : ℕ) :
    Tendsto (fun v : ℝ => Z (bias d)^(-v) * profile d v) (𝓝[>] tau i)
      (𝓝 (Z (bias d)^(-tau i) * profile d (tau i) +
        factorL d / factorA d * jumps d i)) := by
  simp only [unweighted hd,← mul_add]
  exact (curve_right hd i).const_mul _

end

end Collatz.Oscillation
