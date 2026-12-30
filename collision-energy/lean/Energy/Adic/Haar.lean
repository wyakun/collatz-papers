module

public import Energy.Averages
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Energy.Rapid
public import Energy.Limits

@[expose] public section

/-! The uniform rows are integrals with respect to probability Haar measure on ℤ₃. -/

namespace Energy.Adic
open MeasureTheory Filter Topology PadicInt
noncomputable section

scoped instance measurableSpace : MeasurableSpace ℤ_[3] := borel _
scoped instance borelSpace : BorelSpace ℤ_[3] := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts ℤ_[3] :=
  ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ : Set ℤ_[3])).Nonempty; simp⟩

def haar : Measure ℤ_[3] := Measure.addHaarMeasure whole

instance : IsProbabilityMeasure haar :=
  ⟨Measure.addHaarMeasure_self (K₀ := whole)⟩

instance : haar.IsAddHaarMeasure := by unfold haar; infer_instance

def value (d : ℕ) (x : ℤ_[3]) : ℕ := (toZModPow d x).val

def read (d : ℕ) (f : ℕ → ℝ) (x : ℤ_[3]) : ℝ := f (value d x)

lemma read_stable {d m : ℕ} {f : ℕ → ℝ} (h : Level d f) (hd : d ≤ m) (x : ℤ_[3]) :
    f (value m x) = f (value d x) := by
  unfold value
  rw [← zmod_cast_comp_toZModPow d m hd,RingHom.comp_apply,value_reduce h m hd]

lemma read_continuous (d : ℕ) (f : ℕ → ℝ) : Continuous (read d f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ)<(↑(3:ℕ):ℝ)^(-(d:ℤ)) by positivity)]
    with y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  have he := (norm_le_pow_iff_mem_span_pow (y-x) d).mp hy.le
  rw [← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at he
  rw [read,read,value,value,he]

lemma read_integrable (d : ℕ) (f : ℕ → ℝ) : Integrable (read d f) haar :=
  (read_continuous d f).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_read (d : ℕ) (f : ℕ → ℝ) :
    ∫ x, read d f x ∂haar = rowMean d f := by
  let F (y : ZMod (3^d)) (x : ℤ_[3]) := read d f (y.val + x)
  have hi (y : ZMod (3^d)) : Integrable (F y) haar :=
    ((read_continuous d f).comp ((continuous_const (y := (y.val : ℤ_[3]))).add continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsum (x : ℤ_[3]) : ∑ y, F y x = ∑ y : ZMod (3^d), f y.val := by
    simp only [F,read,value,map_add,map_natCast,ZMod.natCast_zmod_val]
    exact Equiv.sum_comp (Equiv.addRight (toZModPow d x)) fun y => f y.val
  rw [mean_residues,eq_div_iff (by positivity)]
  calc
    _ = ∑ _y : ZMod (3^d), ∫ x, read d f x ∂haar := by
      simp [ZMod.card,mul_comm]
    _ = ∑ y, ∫ x, F y x ∂haar := Finset.sum_congr rfl fun y _ =>
      (integral_add_left_eq_self (read d f) (y.val : ℤ_[3])).symm
    _ = _ := by
      rw [← integral_finsetSum _ (fun y _ => hi y)]
      simp_rw [hsum]
      simp

end
end Energy.Adic

/-! Two passages to almost sure limits. We keep real integrals and prove
integrability explicitly when using Fatou's lemma. -/

namespace Energy.Adic
open MeasureTheory Filter Topology
noncomputable section

variable {F : ℕ → ℤ_[3] → ℝ} {f : ℤ_[3] → ℝ}

lemma ct_int {g : ℤ_[3] → ℝ} (h : Continuous g) : Integrable g haar :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma ae_converges (hc : ∀ n, Continuous (F n))
    (hs : Summable (fun n => ∫ x, |F (n+1) x - F n x| ∂haar)) :
    ∀ᵐ x ∂haar, ∃ l : ℝ, Tendsto (fun n => F n x) atTop (𝓝 l) := by
  let H (n : ℕ) (x : ℤ_[3]) := F (n+1) x - F n x
  have hm (i : ℕ) : AEMeasurable (fun x => ‖H i x‖ₑ) haar :=
    ((hc (i+1)).sub (hc i)).measurable.aemeasurable.eNorm
  have hl : (∫⁻ x, ∑' i, ‖H i x‖ₑ ∂haar) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have he (i : ℕ) : (∫⁻ x, ‖H i x‖ₑ ∂haar) = ENNReal.ofReal (∫ x, |F (i+1) x - F i x| ∂haar) := by
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => |F (i+1) x - F i x|)
        (ct_int ((hc (i+1)).sub (hc i)).abs)
        (Eventually.of_forall fun _ => abs_nonneg _)]
      simp only [H, ← Real.norm_eq_abs, ofReal_norm]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => abs_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hl] with x hx
  have h : Summable (fun i => H i x) :=
    (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne).of_norm
  have ht := h.hasSum.tendsto_sum_nat
  have telesc (n : ℕ) : ∑ i ∈ Finset.range n, H i x = F n x - F 0 x :=
    Finset.sum_range_sub (fun i => F i x) n
  simp only [telesc] at ht
  exact ⟨(∑' i, H i x) + F 0 x, by simpa only [sub_add_cancel] using ht.add_const (F 0 x)⟩

theorem fatou_bound {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n, Continuous (F n))
    (hn : ∀ n x, 0 ≤ F n x) (hm : Measurable f)
    (ht : ∀ᵐ x ∂haar, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ n in atTop, ∫ x, F n x ∂haar ≤ B) :
    Integrable f haar ∧ ∫ x, f x ∂haar ≤ B := by
  have hn' : 0 ≤ᵐ[haar] f := ht.mono fun x hx => ge_of_tendsto hx
    (Eventually.of_forall fun n => hn n x)
  have le : (∫⁻ x, ENNReal.ofReal (f x) ∂haar) ≤ ENNReal.ofReal B := by
    let G (i : ℕ) (x : ℤ_[3]) := ENNReal.ofReal (F i x)
    have he : (fun x => ENNReal.ofReal (f x)) =ᵐ[haar]
        fun x => liminf (fun i => G i x) atTop :=
      ht.mono fun _ h => (((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq).symm
    rw [lintegral_congr_ae he]
    apply le_trans (lintegral_liminf_le (u := atTop)
      (f := G) (fun i => (hc i).measurable.ennreal_ofReal))
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [hb] with i hi
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (ct_int (hc i)) (Eventually.of_forall (hn i))]
    exact ENNReal.ofReal_le_ofReal hi
  have hi : Integrable f haar := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn').mpr (lt_of_le_of_lt le ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn'] at le
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).mp le⟩

end
end Energy.Adic

/-! The a.e. limit of the rows and a quantitative L¹ bound. -/

namespace Energy.Adic
open MeasureTheory Filter Topology
noncomputable section

def layer (n : ℕ) := read n (rho n)

def density (x : ℤ_[3]) := liminf (fun n => layer n x) atTop

lemma layer_eq {n m : ℕ} (h : n ≤ m) (x : ℤ_[3]) :
    layer n x = rho n (value m x) := (read_stable (rho_periodic n) h x).symm

lemma layer_ct (n : ℕ) : Continuous (layer n) := read_continuous _ _

lemma density_measurable : Measurable density :=
  Measurable.liminf (fun i => (layer_ct i).measurable)

lemma layer_nonneg (n : ℕ) (x : ℤ_[3]) : 0 ≤ layer n x := rho_nonneg _ _

lemma layer_integral (n : ℕ) : ∫ x, layer n x ∂haar = 1 :=
  (integral_read n _).trans (mean_rho n)

lemma l1_read {n m : ℕ} (h : n ≤ m) :
    ∫ x, |layer m x-layer n x| ∂haar = gap m (rho m) (rho n) := by
  simp_rw [layer_eq h]
  exact integral_read m (fun i => |rho m i - rho n i|)

theorem layer_limit (hm : Mixing) :
    ∀ᵐ x ∂haar, Tendsto (fun n => layer n x) atTop (𝓝 (density x)) := by
  have hs : Summable (fun n => ∫ x, |layer (n+1) x - layer n x| ∂haar) := by
    simp_rw [l1_read (Nat.le_succ _)]
    exact Rapid.summable hm
  filter_upwards [ae_converges layer_ct hs] with x hx
  obtain ⟨l,hl⟩ := hx
  unfold density
  rw [hl.liminf_eq]
  exact hl

theorem density_nonneg (hm : Mixing) : 0 ≤ᵐ[haar] density :=
  (layer_limit hm).mono fun x hx => ge_of_tendsto hx
    (Eventually.of_forall (fun n => layer_nonneg n x))

theorem density_integrable (hm : Mixing) : Integrable density haar :=
  (fatou_bound zero_le_one layer_ct layer_nonneg density_measurable (layer_limit hm)
    (Eventually.of_forall fun n => (layer_integral n).le)).1

theorem l1_rapid (hm : Mixing) :
    Rapid (fun n => ∫ x, |density x - layer n x| ∂haar) := by
  apply (Rapid.absoluteTail hm).of_le
  intro n
  have hf := fatou_bound (F := fun m x => |layer m x-layer n x|)
    (f := fun x => |density x-layer n x|) (tail_nonneg oscill n)
    (fun m => ((layer_ct m).sub (layer_ct n)).abs) (fun _ _ => abs_nonneg _)
    (continuous_abs.measurable.comp (density_measurable.sub (layer_ct n).measurable))
    ((layer_limit hm).mono fun x hx => (hx.sub_const _).abs)
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
    abs_of_nonneg (tail_nonneg _ _)]
  refine (hf ?_).2
  filter_upwards [eventually_ge_atTop n] with m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [l1_read (Nat.le_add_right n k)]
  exact (oscill_block n k).trans (Rapid.sum_block hm n k)

end
end Energy.Adic

/-! Identification by cylinder masses. -/

namespace Energy.Adic
open MeasureTheory Filter Topology PadicInt
noncomputable section

def cylinder (d v : ℕ) : Set ℤ_[3] := {x | value d x = v%3^d}

theorem cylinder_measurable (d v : ℕ) : MeasurableSet (cylinder d v) := by
  let g (i : ℕ) : ℝ := if i = v%3^d then 1 else 0
  have he : cylinder d v = {x | read d g x = 1} := by
    ext x
    simp only [cylinder,read,g,Set.mem_ofPred_eq]
    split <;> simp_all
  rw [he]
  exact measurableSet_eq_fun (read_continuous d g).measurable measurable_const

lemma value_mod {d n : ℕ} (hd : d ≤ n) (x : ℤ_[3]) :
    value n x % 3^d = value d x := by
  unfold value
  rw [← zmod_cast_comp_toZModPow d n hd, RingHom.comp_apply]
  have he : ZMod.castHom (pow_dvd_pow 3 hd) (ZMod (3^d)) (toZModPow n x)
      = ((toZModPow n x).val : ZMod (3^d)) := by
    conv => lhs; arg 2; rw [← ZMod.natCast_zmod_val (toZModPow n x)]
    rw [map_natCast]
  rw [he,ZMod.val_natCast]

lemma layer_cylinder {n d : ℕ} (hd : d ≤ n) (v : ℕ) :
    ∫ x in cylinder d v, layer n x ∂haar = prob d v := by
  have e : (cylinder d v).indicator (layer n) = read n (slice d v (rho n)) := by
    funext x
    simp only [Set.indicator,cylinder, Set.mem_ofPred_eq,layer,read,slice,value_mod hd]
    split <;> simp_all
  rw [← integral_indicator (cylinder_measurable d v),e,integral_read]
  have h := congrFun (coarse_rho hd) v
  rw [coarse] at h
  rw [prob,← h,mul_div_cancel_right₀ _ (by positivity)]

lemma integral_tends {F : ℕ → ℤ_[3] → ℝ} {f : ℤ_[3] → ℝ}
    (hi : ∀ n, Integrable (F n) haar) (hf : Integrable f haar)
    (hr : Rapid (fun n => ∫ x, |f x - F n x| ∂haar)) (s : Set ℤ_[3]) :
    Tendsto (fun n => ∫ x in s, F n x ∂haar) atTop (𝓝 (∫ x in s, f x ∂haar)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr.tends
    (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun n => ?_)
  rw [dist_comm,dist_eq_norm,← integral_sub hf.restrict (hi n).restrict]
  have hu := norm_integral_le_integral_norm (μ := haar.restrict s) (fun x => f x-F n x)
  simp only [Real.norm_eq_abs] at hu ⊢
  exact hu.trans (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => abs_nonneg _) (hf.sub (hi n)).abs)

theorem density_cylinder (hm : Mixing) (d v : ℕ) :
    ∫ x in cylinder d v, density x ∂haar = prob d v := by
  apply tendsto_nhds_unique (integral_tends (fun n => ct_int (layer_ct n))
    (density_integrable hm) (l1_rapid hm) (cylinder d v))
  exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop d).mono fun _ h =>
    layer_cylinder h v)

theorem density_integral (hm : Mixing) : ∫ x, density x ∂haar = 1 := by
  have h : cylinder 0 0 = Set.univ := by
    ext x
    have hu : value 0 x < 1 := ZMod.val_lt (toZModPow (p := 3) 0 x)
    simp only [cylinder,Set.mem_ofPred_eq,Set.mem_univ,iff_true,Nat.zero_mod]
    omega
  simpa only [h,Measure.restrict_univ,prob_zero] using density_cylinder hm 0 0

end
end Energy.Adic
