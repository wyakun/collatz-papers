import Energy.Entropy.Density
import Energy.Adic.Tilted
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

namespace Energy.Entropy
open scoped ENNReal
open MeasureTheory PadicInt Finset TaoCollatz Adic
noncomputable section

/-! The density input can equivalently be stated as absolute continuity
of the infinite series under independent geometric gaps. -/

variable {θ : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1)

def geomWeight (θ : ℝ) (e : ℕ) := if e = 0 then 0 else θ*(1-θ)^(e-1)

include hθ in
lemma geom_nonneg (e : ℕ) : 0 ≤ geomWeight θ e := by
  unfold geomWeight
  split
  · exact le_rfl
  exact mul_nonneg hθ.1.le (pow_nonneg (sub_nonneg.mpr hθ.2.le) _)

include hθ in
lemma geom_total : HasSum (geomWeight θ) 1 := by
  rw [← hasSum_nat_add_iff' 1,sum_range_one,show geomWeight θ 0 = 0 by rfl,sub_zero]
  convert (hasSum_geometric_of_lt_one (sub_nonneg.mpr hθ.2.le)
    (sub_lt_self _ hθ.1)).mul_left θ using 1
  · funext j
    simp [geomWeight]
  · rw [sub_sub_cancel,mul_inv_cancel₀ hθ.1.ne']

def geomGap : PMF ℕ :=
  ⟨fun e => ENNReal.ofReal (geomWeight θ e), by
    have h := ENNReal.ofReal_tsum_of_nonneg (geom_nonneg hθ) (geom_total hθ).summable
    rw [(geom_total hθ).tsum_eq,ENNReal.ofReal_one] at h
    rw [h]
    exact CompleteLattice.summable.hasSum⟩

lemma geom_eval (e : ℕ) : (geomGap hθ e).toReal = geomWeight θ e :=
  ENNReal.toReal_ofReal (geom_nonneg hθ e)

def productGaps : Measure Adic.Stream :=
  Measure.infinitePi (fun _ : ℕ => (geomGap hθ).toMeasure)

def law : Measure ℤ_[3] := (productGaps hθ).map Adic.offset

theorem law_probability : IsProbabilityMeasure (law hθ) := by
  constructor
  rw [law, Measure.map_apply Adic.offset_continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, productGaps]
  exact measure_univ

theorem geometric_gaps :
    ProbabilityTheory.iIndepFun (fun (i : ℕ) (w : Adic.Stream) => w i) (productGaps hθ) ∧
    ∀ i e : ℕ, (productGaps hθ).real {w | w i = e} =
      if e = 0 then 0 else θ*(1-θ)^(e-1) := by
  constructor
  · exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => (geomGap hθ).toMeasure)
      (X := fun _ w => w) (fun _ => measurable_id)
  intro i e
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => (geomGap hθ).toMeasure) i
  have he := congrArg (fun μ : Measure ℕ => μ {e}) h
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at he
  exact (congrArg ENNReal.toReal he).trans (geom_eval hθ e)

theorem geometric_expect (n v : ℕ) :
    ((geomGap hθ).iid n).expect (selects n v) = row θ n v / 3^n := by
  refine Adic.iid_expect _ (row θ) (by rw [geom_eval];rfl) row_zero ?_ n v
  intro k i
  simp only [geom_eval,geomWeight,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  exact row_series hθ k i

theorem law_cylinder (n v : ℕ) :
    (law hθ).real (Adic.cylinder n v) = row θ n v / 3^n := by
  have hh := congrArg (fun μ : Measure (ZMod (3^n)) => (μ {↑v}).toReal)
    (Adic.iid_offset_law (geomGap hθ) n)
  rw [Measure.map_apply (measurable_reduction n) (measurableSet_singleton _),
    reduction_cylinder, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    residue_expect,geometric_expect,ZMod.val_natCast,
    show Adic.cylinder n (v%3^n) = Adic.cylinder n v by simp only [Adic.cylinder,Nat.mod_mod],
    congr_periodic (row_level θ n) (Nat.mod_modEq v (3^n))] at hh
  exact hh

/-- No sign restriction is needed in the cylinder formulation. Splitting
the candidate density into positive and negative parts gives an equality
of finite measures, which can be tested on the finite quotients. -/
theorem density_iff : HasDensity θ ↔ law hθ ≪ Adic.haar := by
  have : IsProbabilityMeasure (law hθ) := law_probability hθ
  constructor
  · rintro ⟨f,hf,h⟩
    let P := Adic.haar.withDensity (fun x => ENNReal.ofReal (f x))
    let N := Adic.haar.withDensity (fun x => ENNReal.ofReal (-f x))
    have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
    have : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hf.neg.2
    have same : law hθ + N = P := by
      apply Adic.quotient_ext
      intro n
      apply Measure.ext_of_singleton
      intro z
      rw [Measure.map_apply (measurable_reduction n) (measurableSet_singleton _),
        Measure.map_apply (measurable_reduction n) (measurableSet_singleton _),
        Adic.reduction_cylinder]
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hi := h n z.val
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn,
        ← law_cylinder hθ,measureReal_def] at hi
      unfold P N
      rw [withDensity_apply _ (Adic.cylinder_measurable _ _),
          withDensity_apply _ (Adic.cylinder_measurable _ _)]
      exact (sub_eq_iff_eq_add.mp hi).symm
    have hle : law hθ ≤ P := (Measure.le_add_right le_rfl).trans_eq same
    exact (Measure.absolutelyContinuous_of_le hle).trans (withDensity_absolutelyContinuous _ _)
  intro h
  refine ⟨fun x => ((law hθ).rnDeriv Adic.haar x).toReal,
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)),fun n v => ?_⟩
  rw [Measure.setIntegral_toReal_rnDeriv h,law_cylinder]

end
end Energy.Entropy
