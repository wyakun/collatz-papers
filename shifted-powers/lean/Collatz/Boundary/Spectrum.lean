module

public import Collatz.Boundary.Square
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

open Powers Rates Collatz.Oscillation

variable {a : ℕ → ℝ} {z ξ c : ℂ} {r K : ℝ}


open MeasureTheory

abbrev Trig := Submodule.span ℂ (Set.range (@fourier 1))

lemma trig_dense (f : ℝ → ℂ) (hf : Integrable f uniformLaw) {ε : ℝ} (he : 0 < ε) :
    ∃ P ∈ Trig, (∫ x, ‖f x - P (x : AddCircle (1:ℝ))‖ ∂uniformLaw) < ε := by
  let F := AddCircle.liftIoc 1 0 f
  have hi : MemLp F 1 AddCircle.haarAddCircle := by
    apply memLp_haarAddCircle_iff.mpr
    apply MemLp.memLp_liftIoc
    rw [zero_add,memLp_one_iff_integrable]
    exact ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mp
      ((integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).mpr hf))
  let u := hi.toLp F
  let L := ContinuousMap.toLp 1 (@AddCircle.haarAddCircle 1 _) ℂ (E := ℂ)
  have hd : u ∈ (Trig.map L.toLinearMap).topologicalClosure := by
    rw [Trig,Submodule.map_span,← Set.range_comp]
    exact (show u ∈ (Submodule.span ℂ (Set.range (@fourierLp 1 _ 1 _))).topologicalClosure by
      rw [span_fourierLp_closure_eq_top (by simp)]; trivial)
  obtain ⟨v,⟨P,hP,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (↑(Trig.map L.toLinearMap) : Set _) from hd) ε he
  refine ⟨P,hP,?_⟩
  change dist u (L P) < ε at hv
  rw [dist_eq_norm,Lp.norm_def,eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)] at hv
  have heq : (∫ t, ‖(u-L P) t‖ ∂AddCircle.haarAddCircle) =
      ∫ t, ‖F t - P t‖ ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (L P),hi.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) AddCircle.haarAddCircle P] with t h1 h2 h3
    exact congrArg norm (h1.trans (congrArg₂ (· - ·) h2 h3))
  rw [heq,AddCircle.integral_haarAddCircle,inv_one,one_smul,
    ← AddCircle.integral_preimage 1 0] at hv
  rw [uniformLaw,integral_Ico_eq_integral_Ioc]
  rw [zero_add] at hv
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hv
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
  rw [show F (x : AddCircle (1:ℝ)) = f x by apply AddCircle.liftIoc_coe_apply; simpa]

lemma geom_mean (hx : ‖ξ‖ = 1) (hn : ξ ≠ 1) : HasMean (fun n => ξ^n) 0 := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := tendsto_const_nhds (x := 2 / ‖ξ-1‖) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero (fun _ => _root_.norm_nonneg _) (fun n => ?_) hh
  simp only [pow_succ,← sum_mul,geom_sum_eq hn,norm_div,norm_mul,hx,mul_one,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans_eq (by rw [norm_pow,hx,one_pow,norm_one,one_add_one_eq_two]))
    (_root_.norm_nonneg _)) (by positivity)

def OffOrbit (ξ : ℂ) := ∀ k : ℤ, ξ ≠ direction 1 ^ k

lemma monomial_phase (k : ℤ) (n : ℕ) :
    fourier k (SquareProfile.phase n : AddCircle (1:ℝ)) = ((direction 1 ^ k)⁻¹)^n := by
  rw [fourier_coe_apply,inv_pow,← zpow_natCast,← zpow_mul,mul_comm k,
    zpow_mul,zpow_natCast,← character_phase,character,← Complex.exp_int_mul,← Complex.exp_neg]
  congr 1
  unfold freq
  push_cast
  ring

def sample (ξ : ℂ) (P : C(AddCircle (1:ℝ),ℂ)) (n : ℕ) :=
  P (SquareProfile.phase n : AddCircle (1:ℝ)) * ξ^n

lemma trig_mean (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ) {P : C(AddCircle (1:ℝ),ℂ)}
    (hP : P ∈ Trig) : HasMean (sample ξ P) 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k,rfl⟩ := hP
    have hp : ‖direction 1 ^ k‖ = 1 := by rw [norm_zpow,norm_direction,one_zpow]
    unfold sample
    simp_rw [monomial_phase,← mul_pow]
    apply geom_mean (by rw [norm_mul,norm_inv,hp,inv_one,hx,one_mul])
    exact fun h => ho k ((inv_mul_eq_one₀ (norm_ne_zero_iff.mp (by rw [hp]; norm_num))).mp h).symm
  | zero => simp [HasMean,sample]
  | add P Q _ _ a b =>
    unfold HasMean at *
    simpa only [sample,ContinuousMap.add_apply,add_mul,sum_add_distrib,add_div,zero_add] using a.add b
  | smul c P _ a =>
    unfold HasMean at *
    simpa only [sample,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,
      ← mul_div_assoc,mul_zero] using a.const_mul c

lemma outside_mean {u f : ℕ → ℂ} (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ)
    {F : ℝ → ℂ} {M : ℝ} (hi : Integrable F uniformLaw)
    (hb : ∀ x ∈ Set.Ico (0:ℝ) 1, ‖F x‖ ≤ M)
    (hc : ∀ᵐ x ∂uniformLaw, ContinuousAt F x)
    (he : Tendsto (fun n => u n - F (SquareProfile.phase n)) atTop (𝓝 0))
    (hf : ∀ n, f n = u n * ξ^n) : HasMean f 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,hP,hp⟩ := trig_dense F hi (half_pos hε)
  let g (x : ℝ) := ‖F x - P (x : AddCircle (1:ℝ))‖
  have hag : Averaged g := by
    apply averaged (M := M+‖P‖)
    · intro x h
      rw [show g x = _ from rfl,abs_of_nonneg (_root_.norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hb x h) (P.norm_coe_le_norm _))
    · filter_upwards [hc] with x h
      have hg : Continuous (fun y : ℝ => P (y : AddCircle (1:ℝ))) := by fun_prop
      exact (h.sub hg.continuousAt).norm
  have ha := avg_transfer (u := fun n => ‖f n - sample ξ P n‖) (by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => _root_.norm_nonneg _) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp he)
    rw [hf,sample,← sub_mul,norm_mul,norm_pow,hx,one_pow,mul_one]
    unfold g
    exact abs_norm_sub_norm_le _ _ |>.trans_eq (by rw [sub_sub_sub_cancel_right])) hag
  have hm := Metric.tendsto_nhds.mp (trig_mean hx ho hP) _ (half_pos hε)
  filter_upwards [ha.eventually (gt_mem_nhds hp),hm] with n hn hn'
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add ?_ hn').trans_eq (add_halves ε))
  rw [dist_eq_norm,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast]
  apply lt_of_le_of_lt _ hn
  rw [avg]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg n)

lemma outside_profile {d : ℕ} (hd : 2 ≤ d) (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ) :
    HasMean (fun n => (scaled d n:ℂ)*ξ^n) 0 := by
  apply outside_mean (u := fun n => (scaled d n:ℂ)) (F := fun x => (profile d x:ℂ))
    (M := factorL d / factorA d * ceiling d) hx ho
  · by_contra h
    apply transform_ne hd 0
    simpa only [transform,character,freq,Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one]
      using (integral_undef h)
  · intro x h
    have hp : 0 < profile d x := mul_pos (highCurve_pos hd _) (curve_pos hd _)
    rw [Complex.norm_of_nonneg hp.le]
    exact (profile_bounds hd h.1 h.2.le).2
  · filter_upwards [curve_ae hd] with x h
    exact Complex.continuous_ofReal.continuousAt.comp ((highCurve_continuous hd).continuousAt.mul h)
  · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (scaled_survival hd)
  · intro n; rfl

theorem square_off (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (generating 2) (r * ((exp (rate 2):ℂ)*ξ)))
      (𝓝[<] 1) (𝓝 0) := by
  have hm : HasMean (modulated (survival 2) ξ) 0 := by
    simpa only [HasMean,modulated,rescaled_square] using outside_profile le_rfl hx ho
  have ht := square_size.limit hx hm
  rw [mul_zero,zero_div] at ht
  exact ht

theorem higher_off {d : ℕ} (hd : 3 ≤ d) (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ) :
    Tendsto (fun r : ℝ => (1-(r:ℂ)) * generating d (r * ((exp (rate d):ℂ)*ξ)))
      (𝓝[<] 1) (𝓝 0) := by
  have he (t : ℕ) (r : ℝ) : (scaled d t:ℂ)*ξ^t * (r:ℂ)^t =
      (survival d t:ℂ)*((r:ℂ)*((exp (rate d):ℂ)*ξ))^t := by
    rw [scaled,scaleP,ite_eq_right (by omega),HigherProfile.rescale,exp_nat_mul,
      mul_pow,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have ht := cesaro_abel (f := fun n => (scaled d n:ℂ)*ξ^n)
    (outside_profile (by omega : 2 ≤ d) hx ho) (by
      intro r hr hl
      simp only [he]
      apply (summable_iff hd _).mpr
      rw [norm_mul,Complex.norm_of_nonneg hr.le,norm_mul,hx,mul_one,
        Complex.norm_of_nonneg (exp_pos _).le]
      exact mul_lt_of_lt_one_left (exp_pos _) hl)
  simp_rw [he] at ht
  exact ht

end

end Collatz.Boundary
