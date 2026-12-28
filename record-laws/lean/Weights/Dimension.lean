module

public import Weights.Gains

/-! The full-dimensional family of paths with a fixed positive margin and square-root log gain. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped ENNReal

lemma log_squeeze {u f : ℕ → ℝ} (a b c d e : ℝ) (hu : Tendsto u atTop atTop)
    (h : ∀ᶠ n in atTop, u n*a+b+c*log (u n) ≤ f n ∧ f n ≤ u n*a+d+e*log (u n)) :
    Tendsto (fun n => f n / u n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n => log (u n) / u n) atTop (𝓝 0) := by
    simpa [comp_def] using ((isLittleO_log_rpow_atTop (zero_lt_one : (0:ℝ)<1)).tendsto_div_nhds_zero.comp hu)
  have ht (x y : ℝ) : Tendsto (fun n => (u n*a+x+y*log (u n)) / u n) atTop (𝓝 a) := by
    have he := ((tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := x)).div_atTop hu)).add
      (hl.const_mul y)
    simp only [add_zero,mul_zero] at he
    apply he.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht b c) (ht d e)
  · filter_upwards [h,hu.eventually (eventually_ge_atTop 0)] with n hn hp
    exact div_le_div_of_nonneg_right hn.1 hp
  filter_upwards [h,hu.eventually (eventually_ge_atTop 0)] with n hn hp
  exact div_le_div_of_nonneg_right hn.2 hp

variable {z : Ω} {ν : Measure Ω} {c C : ℝ}

lemma growth (hz : z ∈ remains c) (hc : 0 ≤ c)
    (h : ∀ᶠ n in atTop, lowerAt (blockOf (stamp z n)) < posAt z (stamp z n) ∧
      posAt z (stamp z n) < capAt (blockOf (stamp z n))) : rising z := by
  have hu := ladder_top hz hc
  have ht := (h.and (eventually_gt_atTop 0)).mono fun n hn =>
    X_log rfl (X_posAt hz hc hn.2) hn.1.1 hn.1.2
  have hl := log_squeeze (f := fun n => log (X z n)) (log 2) (log (log 3)-log 2) (-2)
    (log (log 3)+log 8-log 2) 1 hu (by
      filter_upwards [ht] with n hn
      simpa only [neg_mul,one_mul,sub_eq_add_neg] using hn.2)
  have hd := log_squeeze (f := fun n => log n) (2*log 2) (-(2*log 2+log 3)) 0 0 0 hu (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [zero_mul,add_zero,sub_eq_add_neg] using stamp_log hz hc hn)
  have hp := log2pos
  have he : Tendsto (fun n => log (X z n)/log n) atTop (𝓝 (1/2)) := by
    have hh := hl.div hd (by positivity)
    rw [show log 2/(2*log 2)=1/2 by field_simp] at hh
    apply hh.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  refine ⟨fun n => log (X z n)/log n - 1/2,by simpa using he.sub_const (1/2),?_⟩
  filter_upwards [ht,eventually_gt_atTop 1] with n hn h₁
  refine ⟨hn.1,?_⟩
  rw [add_sub_cancel,← logb,Real.rpow_logb (by positivity) (by exact_mod_cast h₁.ne') hn.1]

theorem PathLaw.rises (H : PathLaw ν c C) :
    ∀ᵐ z ∂ν, address z ∈ risingSet c := by
  filter_upwards [H.survives,H.envelope,H.late_high] with z hz he hl
  refine ⟨z,⟨hz,growth hz H.margin.le ?_⟩,rfl⟩
  have ht := stamp_top hz H.margin.le
  filter_upwards [(block_top.comp ht).eventually he, (block_top.comp ht).eventually hl,
    ht.eventually (eventually_gt_atTop 0)] with n hu hd hn
  exact ⟨hd _ (inside hn).1 (inside hn).2,hu _ (inside hn).2⟩

lemma rising_sub (hc : 0 ≤ c) : risingSet c ⊆ tree :=
  Set.Subset.trans (Set.image_mono (show {z | z ∈ remains c ∧ rising z} ⊆ remains c from
    fun _ hz => hz.1)) (paths_sub hc)

theorem positive_dimension : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal theta ≤ dimH (risingSet c) ∧
    ∀ B ≥ bigB, Measure.mkMetric (fine B) (risingSet c) = ∞ := by
  obtain ⟨ν,c,C,H⟩ := path_measure
  exact ⟨c,H.margin,H.dim_lower H.rises,fun _ hb => H.large H.rises hb⟩

theorem tree_dimension (cert : Grid.Certificate) :
    dimH tree = ENNReal.ofReal theta ∧ Measure.hausdorffMeasure theta tree = 0 ∧
      ∃ c : ℝ, 0 < c ∧ dimH (risingSet c) = ENNReal.ofReal theta ∧
        ∀ B ≥ bigB, Measure.mkMetric (fine B) (risingSet c) = ∞ := by
  obtain ⟨c,hc,hl,hB⟩ := positive_dimension
  have h := dimH_mono (rising_sub hc.le)
  have hu := dimension_upper cert
  exact ⟨hu.antisymm (hl.trans h),entropy_null cert,c,hc,(h.trans hu).antisymm hl,hB⟩

end
end Collatz.Weights
