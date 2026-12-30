module

public import Energy.Adic.Haar
public import Energy.Moment.Upgrade
public import Energy.Limits

@[expose] public section

/-! The product involves two affine-related points. The almost sure limit
on the second arm requires a separate null-set argument. -/

namespace Energy.Adic
open MeasureTheory Filter Topology PadicInt
noncomputable section

def affine (x : ℤ_[3]) := 3*x+1

def mixed (x : ℤ_[3]) := density x * density (affine x)

def mixedLayer (n : ℕ) := read n (pair n)

lemma affine_ct : Continuous affine := by unfold affine; fun_prop

lemma mixed_measurable : Measurable mixed :=
  density_measurable.mul (density_measurable.comp affine_ct.measurable)

lemma value_affine (n : ℕ) (x : ℤ_[3]) :
    value (n+1) (affine x) = 3*value n x + 1 := by
  let a := value (n+1) x
  have he : value (n+1) (affine x) = (3*a+1)%3^(n+1) := by
    rw [value,← ZMod.val_natCast]
    simp [affine,a,value,map_ofNat]
  rw [he, ← value_mod n.le_succ x]
  change (3*a+1)%3^(n+1) = 3*(a%3^n)+1
  rw [pow_succ' (3:ℕ)]
  have hv := Nat.mod_lt a (by positivity : 0 < 3^n)
  apply Nat.ModEq.eq_of_lt_of_lt _ (Nat.mod_lt _ (by positivity)) (by omega)
  exact (Nat.mod_modEq _ _).trans (((Nat.mod_modEq a (3^n)).symm.mul_left' 3).add_right 1)

lemma affine_layer {n m : ℕ} (h : n ≤ m) (x : ℤ_[3]) :
    layer (n+1) (affine x) = rho (n+1) (3*value m x + 1) := by
  rw [layer_eq (Nat.succ_le_succ h),value_affine]

theorem affine_limit (hm : Mixing) :
    ∀ᵐ x ∂haar, Tendsto (fun n => layer (n+1) (affine x)) atTop (𝓝 (density (affine x))) := by
  let F (n : ℕ) (x : ℤ_[3]) := layer (n+1) (affine x)
  have hs : Summable (fun n => ∫ x, |F (n+1) x - F n x| ∂haar) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun n => ?_) (((Rapid.shift hm 1).mul_left 3).summable)
    have he : (fun x => |F (n+1) x - F n x|) =
        read (n+1) (fun i => |rowDiff (n+1) (3*i+1)|) := by
      funext x
      dsimp only [F]
      rw [affine_layer le_rfl,affine_layer n.le_succ]
      rfl
    rw [he,integral_read]
    exact mean_odd (fun i => |rowDiff (n+1) i|) _ (fun _ => abs_nonneg _)
  filter_upwards [ae_converges (F := F) (fun n => (layer_ct _).comp affine_ct) hs] with x hx
  obtain ⟨l,hl⟩ := hx
  have hl' : Tendsto (fun n => layer n (affine x)) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mp hl
  unfold density
  rw [hl'.liminf_eq]
  exact hl

theorem mixed_exists (hm : Mixing) :
    ∀ᵐ x ∂haar, Tendsto (fun n => mixedLayer n x) atTop (𝓝 (mixed x)) := by
  filter_upwards [layer_limit hm,affine_limit hm] with x hx hy
  apply (hx.mul hy).congr
  intro n
  rw [affine_layer le_rfl]
  rfl

end
end Energy.Adic

/-! A uniform finite Cauchy bound gives a rate for the actual limit.
Both integrability claims are explicit in the conclusion. -/

namespace Energy.Adic
open MeasureTheory Filter Topology Real
noncomputable section

structure Strong (p : ℝ) (F : ℕ → ℤ_[3] → ℝ) (f : ℤ_[3] → ℝ) : Prop where
  integrable : Integrable (fun z => |f z|^p) haar
  error_integrable : ∀ n, Integrable (fun z => |f z - F n z|^p) haar
  rate : Rapid (fun n => ∫ z, |f z - F n z|^p ∂haar)

variable {F : ℕ → ℤ_[3] → ℝ} {f : ℤ_[3] → ℝ} {p : ℝ}

lemma abs_pow_ct (hp : 0 ≤ p) : Continuous (fun x : ℝ => |x| ^ p) :=
  continuous_abs.rpow_const (fun _ => Or.inr hp)

theorem strong_of_bounds (hp : 0 ≤ p) (hc : ∀ n, Continuous (F n)) (hmeas : Measurable f)
    (ht : ∀ᵐ z ∂haar, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ n, ∫ z, |F n z|^p ∂haar ≤ B)
    {e : ℕ → ℝ} (he : Rapid e)
    (hd : ∀ n m, n ≤ m → ∫ z, |F m z-F n z|^p ∂haar ≤ e n) :
    Strong p F f := by
  have h0 : Integrable (fun z => |f z|^p) haar :=
    (fatou_bound (F := fun n z => |F n z|^p) hB
      (fun n => (abs_pow_ct hp).comp (hc n))
      (fun _ _ => rpow_nonneg (abs_nonneg _) _)
      ((abs_pow_ct hp).measurable.comp hmeas)
      (ht.mono fun _ h => ((abs_pow_ct hp).tendsto _).comp h)
      (Eventually.of_forall hu)).1
  have h1 (n : ℕ) : Integrable (fun z => |f z - F n z|^p) haar ∧
      ∫ z, |f z - F n z|^p ∂haar ≤ |e n| := by
    refine fatou_bound (F := fun m z => |F m z - F n z|^p)
      (abs_nonneg _) (fun m => (abs_pow_ct hp).comp ((hc m).sub (hc n)))
      (fun _ _ => rpow_nonneg (abs_nonneg _) _)
      ((abs_pow_ct hp).measurable.comp (hmeas.sub (hc n).measurable))
      (ht.mono fun _ h => ((abs_pow_ct hp).tendsto _).comp (h.sub_const _)) ?_
    exact (eventually_ge_atTop n).mono fun m h => (hd n m h).trans (le_abs_self _)
  refine ⟨h0, fun n => (h1 n).1, he.of_le (fun n => ?_)⟩
  rw [abs_of_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)]
  exact (h1 n).2

end
end Energy.Adic

/-! Higher integrability and convergence of the actual products
and the ordered off-diagonal contributions. -/

namespace Energy.Adic
open MeasureTheory Filter Topology Real Binary
noncomputable section

def offLayer (n : ℕ) := read (n+1) (off n)

def offLimit (z : ℤ_[3]) := liminf (fun n => offLayer n z) atTop

lemma off_integral (n : ℕ) : ∫ z, offLayer n z ∂haar = increment n :=
  (integral_read (n+1) _).trans (off_mean n)

lemma mixed_integral (n : ℕ) :
    (2/3) * (∫ z, mixedLayer n z ∂haar) = increment n := by
  rw [mixedLayer,integral_read,increment_pair]

lemma mixed_diff (p : ℝ) {n m : ℕ} (h : n ≤ m) :
    ∫ z, |mixedLayer m z - mixedLayer n z|^p ∂haar =
      rowMean m (fun i => |pair m i - pair n i|^p) := by
  simp only [mixedLayer,read,← read_stable (pair_level n) h]
  exact integral_read m (fun i => |pair m i - pair n i|^p)

lemma ordered_diff (p : ℝ) {n m : ℕ} (h : n ≤ m) :
    ∫ z, |offLayer m z - offLayer n z|^p ∂haar =
      rowMean (m+1) (fun i => |off m i - off n i|^p) := by
  simp only [offLayer,read,← read_stable (off_level n) (Nat.succ_le_succ h)]
  exact integral_read (m+1) (fun i => |off m i - off n i|^p)

lemma off_ct (n : ℕ) : Continuous (offLayer n) := read_continuous _ _

theorem off_exists (hm : Mixing) :
    ∀ᵐ z ∂haar, Tendsto (fun n => offLayer n z) atTop (𝓝 (offLimit z)) := by
  obtain ⟨_,_,_,hr⟩ := mixed_powers hm
  have hs : Summable (fun n => ∫ z, |offLayer (n+1) z - offLayer n z| ∂haar) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun n => ?_) (hr.mul_left (2/3)).summable
    have h := (ordered_diff 1 n.le_succ).trans_le (off_diff le_rfl n.le_succ)
    simpa only [rpow_one,changeCost] using h
  filter_upwards [ae_converges off_ct hs] with x hx
  obtain ⟨l,hl⟩ := hx
  unfold offLimit
  rw [hl.liminf_eq]
  exact hl

theorem strong_both (hm : Mixing) {p : ℝ} (hp : 1 ≤ p) (hr : Rapid (changeCost p)) :
    Strong p mixedLayer mixed ∧ Strong p offLayer offLimit := by
  have hzero := zero_le_one.trans hp
  have hu : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, rowMean n (fun i => pair n i ^ p) ≤ B := by
    have h := higher_uniform (p := p-1) (by rwa [show 1+(p-1)=p by ring])
    simpa only [higher,show 1+(p-1)=p by ring] using h
  obtain ⟨B,hB,h⟩ := hu
  have hc (n m : ℕ) (hle : n ≤ m) :
      rowMean m (fun i => |pair m i - pair n i|^p) ≤ tail (changeCost p) n :=
    (mean_le m (fun _ => diff_power hp (pair_nonneg _ _) (pair_nonneg _ _))).trans
      (telescope_change hr n m hle)
  constructor
  · refine strong_of_bounds hzero (fun n => read_continuous _ _) mixed_measurable
      (mixed_exists hm) hB ?_ hr.absoluteTail ?_
    · intro n
      have he := integral_read n (fun i => pair n i ^ p)
      simp only [mixedLayer,read,abs_of_nonneg (pair_nonneg _ _)]
      exact he.trans_le (h n)
    intro n m hle
    rw [mixed_diff _ hle]
    exact hc _ _ hle
  refine strong_of_bounds hzero off_ct (Measurable.liminf (fun n => (off_ct n).measurable))
    (off_exists hm) (mul_nonneg (by positivity : (0:ℝ) ≤ 2^p/3) hB) ?_
    (hr.absoluteTail.mul_left (2^p/3)) ?_
  · intro n
    have he := integral_read (n+1) (fun i => off n i ^ p)
    simp only [offLayer,read,abs_of_nonneg (off_nonneg _ _)]
    exact he.trans_le ((off_power hp n).trans (mul_le_mul_of_nonneg_left (h n) (by positivity)))
  intro n m hle
  rw [ordered_diff _ hle]
  exact (off_diff hp hle).trans (mul_le_mul_of_nonneg_left (hc _ _ hle) (by positivity))

theorem higher_limits (hm : Mixing) :
    ∃ δ : ℝ, 0 < δ ∧ Strong (1+δ) mixedLayer mixed ∧ Strong (1+δ) offLayer offLimit := by
  obtain ⟨δ,hδ,hr,_⟩ := mixed_powers hm
  exact ⟨δ,hδ,strong_both hm (by linarith) hr⟩

end
end Energy.Adic

/-! Two Haar integral representations of the slope. -/

namespace Energy.Adic
open MeasureTheory Filter Topology
noncomputable section

lemma Strong.at_one {F : ℕ → ℤ_[3] → ℝ} {f : ℤ_[3] → ℝ} (hs : Strong 1 F f)
    (hf : Measurable f) (hc : ∀ n, Continuous (F n)) :
    Integrable f haar ∧ Rapid (fun n => ∫ z, |f z-F n z| ∂haar) ∧
    Tendsto (fun n => ∫ z, F n z ∂haar) atTop (𝓝 (∫ z, f z ∂haar)) := by
  have h := hs.integrable
  have hr := hs.rate
  simp only [Real.rpow_one] at h hr
  have hi : Integrable f haar :=
    h.mono hf.aestronglyMeasurable (Eventually.of_forall fun _ => by simp)
  refine ⟨hi,hr,?_⟩
  simpa only [Measure.restrict_univ] using integral_tends (fun n => ct_int (hc n)) hi hr Set.univ

theorem slope_identities (hm : Mixing) :
    Integrable mixed haar ∧ Integrable offLimit haar ∧
    slope = (2/3) * (∫ z, density z * density (3*z+1) ∂haar) ∧
    slope = ∫ z, offLimit z ∂haar := by
  obtain ⟨_,_,_,h⟩ := mixed_powers hm
  obtain ⟨h1,h2⟩ := strong_both hm le_rfl h
  obtain ⟨hi,_,hu⟩ := h1.at_one mixed_measurable (fun n => read_continuous _ _)
  obtain ⟨hj,_,hv⟩ := h2.at_one (Measurable.liminf (fun n => (off_ct n).measurable)) off_ct
  have ht := increments_limit hm (pairMoment_of_mixing hm)
  exact ⟨hi,hj,tendsto_nhds_unique ht ((hu.const_mul (2/3)).congr mixed_integral),
    tendsto_nhds_unique ht (hv.congr off_integral)⟩

end
end Energy.Adic
