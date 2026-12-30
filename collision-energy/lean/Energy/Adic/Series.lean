import Energy.Tao
import Energy.Adic.Haar
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The infinite geometric series and its Haar density

Coordinates start at zero. The j-th summand uses the first j+1 gaps.
The probability space is the countable product of the geometric law
in TaoCollatz. Reduction of the continuous sum gives its finite Syracuse
variable for every list, before passing to distributions.
-/

namespace Energy.Adic
open scoped ENNReal
open PadicInt MeasureTheory Filter Topology Finset TaoCollatz
noncomputable section

abbrev Stream := ℕ → ℕ

def term (j : ℕ) (w : Stream) : ℤ_[3] :=
  (3:ℤ_[3])^j * (2:ℤ_[3]).inv ^ (∑ i ∈ range (j+1), w i)

def offset (w : Stream) : ℤ_[3] := ∑' j, term j w

lemma term_norm (j : ℕ) (w : Stream) :
    ‖term j w‖ ≤ ((3:ℝ)⁻¹)^j := by
  have h : ‖(3:ℤ_[3])‖ = (3:ℝ)⁻¹ := by simpa using (norm_p (p := 3))
  rw [term,norm_mul,norm_pow,h]
  exact mul_le_of_le_one_right (by positivity) (norm_le_one _)

lemma converges : Summable (fun j : ℕ => ((3:ℝ)⁻¹)^j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem offset_hasSum (w : Stream) : HasSum (fun j => term j w) (offset w) :=
  (Summable.of_norm_bounded converges (fun j => term_norm j w)).hasSum

lemma term_continuous (j : ℕ) : Continuous (term j) := by
  apply continuous_const.mul
  apply (continuous_of_discreteTopology (f := fun a : ℕ => (2:ℤ_[3]).inv ^ a)).comp
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

lemma offset_continuous : Continuous offset :=
  continuous_tsum term_continuous converges term_norm

lemma two_unit : (2:ℤ_[3]).inv * 2 = 1 := by
  apply PadicInt.inv_mul
  simpa using (norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)

lemma two_inv (d : ℕ) : toZModPow d (2:ℤ_[3]).inv = (2 : ZMod (3^d))⁻¹ := by
  have h := congrArg (toZModPow d) two_unit
  rw [map_mul,map_ofNat,map_one] at h
  apply left_inv_eq_right_inv h
  apply ZMod.mul_inv_of_unit
  simpa using (ZMod.isUnit_iff_coprime 2 (3^d)).mpr (Energy.coprime d)

def first (d : ℕ) (w : Stream) (i : Fin d) : ℕ := w i

def residue (d : ℕ) (a : Fin d → ℕ) : ZMod (3^d) :=
  ∑ j ∈ range d, (3:ZMod (3^d))^j * (2:ZMod (3^d))⁻¹ ^ TaoCollatz.pre a (j+1)

lemma term_zero {d j : ℕ} (h : d ≤ j) (w : Stream) :
    toZModPow d (term j w) = 0 := by
  have hp : (3:ZMod (3^d))^d = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (3^d))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [term,map_mul,map_pow,map_ofNat,pow_add,hp,zero_mul,zero_mul]

theorem offset_mod (w : Stream) (d : ℕ) :
    toZModPow d (offset w) = residue d (first d w) := by
  have ht := (offset_hasSum w).tendsto_sum_nat
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop d).and (Metric.tendsto_nhds.mp ht _
    (show (0:ℝ) < (↑(3:ℕ):ℝ)^(-(d:ℤ)) by positivity))).exists
  rw [dist_eq_norm] at he
  have heq := (norm_le_pow_iff_mem_span_pow _ d).mp he.le
  rw [← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero,map_sum] at heq
  rw [← heq,← sum_subset (range_mono hm) (fun j _ hj => term_zero
    (not_lt.mp (mt mem_range.mpr hj)) w)]
  apply sum_congr rfl
  intro j hj
  have hn : (∑ i ∈ range (j+1), w i) = TaoCollatz.pre (first d w) (j+1) := by
    apply sum_congr rfl
    intro i hi
    have h : i < d := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hj)
    rw [dite_eq_left h]
    rfl
  rw [term,map_mul,map_pow,map_pow,map_ofNat,two_inv,hn]

lemma reduction_cylinder (d : ℕ) (z : ZMod (3^d)) :
    (toZModPow d : ℤ_[3] →+* _) ⁻¹' {z} = cylinder d z.val := by
  ext x
  simp only [Set.mem_preimage,Set.mem_singleton_iff,cylinder,Set.mem_ofPred_eq,
    Nat.mod_eq_of_lt z.val_lt,value]
  exact (ZMod.val_injective _).eq_iff.symm

lemma measurable_reduction (d : ℕ) : Measurable (toZModPow d : ℤ_[3] →+* _) :=
  measurable_to_countable' fun z => (reduction_cylinder d z).symm ▸ cylinder_measurable d z.val

def gaps : Measure Stream := Measure.infinitePi (fun _ : ℕ => geomHalf.toMeasure)

instance : IsProbabilityMeasure gaps := by unfold gaps; infer_instance

theorem iid_first_law (p : PMF ℕ) (d : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).map (first d) = (p.iid d).toMeasure := by
  rw [show (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).map (first d) =
      Measure.infinitePi (fun _ : Fin d => p.toMeasure) from
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => p.toMeasure)
      (f := fun i : Fin d => i.val) Fin.val_injective, Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.iid_apply_eq_prod]
  exact prod_congr rfl fun i _ => p.toMeasure_apply_singleton _ (measurableSet_singleton _)

theorem first_law (d : ℕ) : gaps.map (first d) = (geomHalf.iid d).toMeasure :=
  iid_first_law geomHalf d

theorem iid_offset_law (p : PMF ℕ) (d : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ => p.toMeasure)).map offset).map (toZModPow d) =
      ((p.iid d).map (residue d)).toMeasure := by
  have he : (toZModPow d) ∘ offset = residue d ∘ first d := funext fun w => offset_mod w d
  have hm : Measurable (first d) := by unfold first; fun_prop
  rw [Measure.map_map (measurable_reduction d) offset_continuous.measurable, he,
    ← Measure.map_map (Measurable.of_discrete (f := residue d)) hm, iid_first_law,
    PMF.toMeasure_map _ _ Measurable.of_discrete]

theorem offset_law (d : ℕ) :
    (gaps.map offset).map (toZModPow d) = (syracZ d).toMeasure :=
  iid_offset_law geomHalf d

end
end Energy.Adic

/-! Equality of Borel measures via continuous tests on finer and finer quotients. -/

namespace Energy.Adic
open scoped ENNReal
open PadicInt MeasureTheory Filter Topology Finset TaoCollatz
noncomputable section

lemma limit_value (x : ℤ_[3]) :
    Tendsto (fun d => (value d x : ℤ_[3])) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [converges.tendsto_atTop_zero.eventually_lt_const hε] with d hd
  rw [dist_eq_norm]
  have h : ‖(value d x : ℤ_[3]) - x‖ ≤ (↑(3:ℕ):ℝ)^(-(d:ℤ)) := by
    rw [norm_le_pow_iff_mem_span_pow,← ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast,
      value,ZMod.natCast_zmod_val,sub_self]
  rw [zpow_neg,zpow_natCast,← inv_pow] at h
  exact lt_of_le_of_lt h (by simpa using hd)

lemma test_limit (μ : Measure ℤ_[3]) [IsFiniteMeasure μ] (f : BoundedContinuousFunction ℤ_[3] ℝ) :
    Tendsto (fun d => ∫ z : ZMod (3^d), f z.val ∂μ.map (toZModPow d)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h (d : ℕ) : (∫ z : ZMod (3^d), f z.val ∂μ.map (toZModPow d)) =
      ∫ x, f (value d x) ∂μ :=
    integral_map (measurable_reduction d).aemeasurable Measurable.of_discrete.aestronglyMeasurable
  simp only [h]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun d => (read_continuous d (fun v => f v)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun d => Eventually.of_forall fun x => f.norm_coe_le_norm _
  · exact Eventually.of_forall fun x => (f.continuous.tendsto x).comp (limit_value x)

theorem quotient_ext {μ ν : Measure ℤ_[3]} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d, μ.map (toZModPow d) = ν.map (toZModPow d)) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have a := test_limit μ f
  simp only [h] at a
  exact tendsto_nhds_unique a (test_limit ν f)

theorem offset_density :
    gaps.map offset = haar.withDensity (fun z => ENNReal.ofReal (density z)) := by
  have hi := density_integrable verified_mixing
  have := isFiniteMeasure_withDensity_ofReal hi.2
  apply quotient_ext
  intro d
  rw [offset_law]
  apply Measure.ext_of_singleton
  intro z
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), syracZ_eq,
    Measure.map_apply (measurable_reduction d) (measurableSet_singleton _),
    reduction_cylinder,withDensity_apply _ (cylinder_measurable _ _),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_restrict_of_ae (density_nonneg verified_mixing)),density_cylinder verified_mixing]

theorem iid_gaps :
    ProbabilityTheory.iIndepFun (fun (i : ℕ) (w : Stream) => w i) gaps ∧
    ∀ i e : ℕ, gaps {w | w i = e} = if e = 0 then 0 else (2:ℝ≥0∞)⁻¹ ^ e := by
  constructor
  · exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => geomHalf.toMeasure)
      (X := fun _ w => w) (fun _ => measurable_id)
  intro i e
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => geomHalf.toMeasure) i
  have he := congrArg (fun μ : Measure ℕ => μ {e}) h
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at he
  exact he

end
end Energy.Adic
