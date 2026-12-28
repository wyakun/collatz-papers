module
public import Crossings.PrescriptionBridge.Data

/-! Level coordinates and the actual limiting height profile. -/
@[expose] public section
noncomputable section
namespace Crossings.PrescriptionBridge
open Function Filter Set Geometry MeasureTheory
open scoped Topology

variable {x : ℕ → ℕ} {l m : ℕ} {F Z : Set ℝ} {U : Ultrafilter ℕ}

theorem duration_grow (lp : 0 < l) : Tendsto (duration l) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans ((Nat.lt_pow_self (by decide : 1 < 4)).le.trans
    (Nat.le_mul_of_pos_left _ lp))

theorem Realized.window (r : Realized x l m Z) (lp : 0 < l)
    (U : Ultrafilter ℕ) (inf : (U : Filter ℕ) ≤ atTop) : Nonempty (Orbit U l x) := by
  apply Finite.window_exists inf ((duration_grow lp).mono_left inf)
    (Eventually.of_forall fun n => lt_of_lt_of_le (by positivity) (r.size n).1)
    (L:=1+(2*l+2:ℝ))
  filter_upwards [((duration_large lp).eventually (eventually_ge_atTop 1)).filter_mono inf]
    with n hn
  have b := (abs_le.mp (r.profile n 0 (Nat.zero_le _))).2
  simp only [iterate_zero,id_eq,Nat.cast_zero,mul_zero,add_zero] at b
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

/-- The image of a time interval uses the same endpoint convention. -/
def levels (hv : 0 < velocity l m) : ℝ ≃o ℝ where
  toFun := level l m
  invFun := fun h => (h / Real.log 2 - 1) / velocity l m
  left_inv := by
    intro t
    dsimp only
    rw [level,mul_div_cancel_right₀ _ log_two_pos.ne',add_sub_cancel_left,
      mul_div_cancel_left₀ _ hv.ne']
  right_inv := by
    intro h
    rw [level,mul_div_cancel₀ _ hv.ne',add_sub_cancel,div_mul_cancel₀ _ log_two_pos.ne']
  map_rel_iff' := by
    intro t u
    change level l m t ≤ level l m u ↔ t ≤ u
    rw [level,level,mul_le_mul_iff_left₀ log_two_pos,add_le_add_iff_left,
      mul_le_mul_iff_right₀ hv]

variable (W : Orbit U l x)

theorem affine (p : Profile x l m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    W.p t = level l m t := by
  have date : W.scale.Rate (fun n => (W.date t n:ℝ)) t :=
    W.date_lim (by rw [Finite.full_time W]; exact ht)
  have mid := W.scale.rate_self.add (date.mul (velocity l m))
  have err := W.scale.rate_const (2*l+2)
  have a := mid.sub err
  have b := mid.add err
  rw [sub_zero] at a
  rw [add_zero] at b
  have bits_rate : W.scale.Rate (fun n => bits (step^[W.date t n] (x n)))
      (1 + velocity l m * t) := by
    apply a.squeeze b
    refine Eventually.of_forall fun n => ?_
    have v := abs_le.mp (p n _ (W.date_le t n))
    change (duration l n:ℝ) + velocity l m * W.date t n - (2*l+2) ≤ _ ∧
      _ ≤ (duration l n:ℝ) + velocity l m * W.date t n + (2*l+2)
    constructor <;> linarith [v.1,v.2]
  rw [level,mul_comm]
  apply tendsto_nhds_unique (W.p_date t)
  exact (bits_rate.mul (Real.log 2)).congr
    (y:=fun n => Geometry.ht (x n) (W.date t n)) (Eventually.of_forall fun n => by
      dsimp only
      rw [ht_eq_bits,mul_comm])

theorem endpoints (p : Profile x l m) (hv : 0 < velocity l m) :
    W.p₀ = Real.log 2 ∧ W.h₀ = Real.log 2 ∧ W.θ = (1 + velocity l m) * Real.log 2 := by
  have start := affine W p 0 (by simp)
  have terminal := affine W p 1 (by simp)
  simp only [level,mul_zero,add_zero,one_mul] at start
  simp only [level,mul_one] at terminal
  refine ⟨W.p_zero.symm.trans start,le_antisymm ?_ ?_,?_⟩
  · exact (W.h₀_le (left_mem_Icc.mpr W.T_nonneg)).trans_eq start
  · apply le_low W.T_nonneg
    intro t ht
    rw [Finite.full_time W] at ht
    rw [← start,affine W p _ ht,affine W p 0 (by simp)]
    exact (levels hv).monotone ht.1
  · rw [Window.θ,Finite.full_time W,terminal]

theorem band_image (p : Profile x l m) (hv : 0 < velocity l m) :
    W.band = level l m '' Ioo 0 1 := by
  obtain ⟨_,a,b⟩ := endpoints W p hv
  rw [Window.band,a,b]
  change _ = levels hv '' Ioo 0 1
  rw [(levels hv).image_Ioo]
  change _ = Ioo (level l m 0) (level l m 1)
  simp only [level,mul_zero,add_zero,one_mul,mul_one]

theorem inverse (p : Profile x l m) (hv : 0 < velocity l m) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    W.q (level l m t) = t := by
  have mem : level l m t ∈ W.band := (band_image W p hv).symm ▸ mem_image_of_mem _ ht
  have mq := W.q_mem (level l m t)
  rw [Finite.full_time W] at mq
  apply (levels hv).injective
  exact (affine W p _ mq).symm.trans (W.p_q mem)

theorem no_jumps (p : Profile x l m) (hv : 0 < velocity l m)
    (h : ℝ) (hh : h ∈ W.band) : ContinuousAt W.q h := by
  refine (levels hv).symm.continuous.continuousAt.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hh] with y hy
  change y ∈ W.band at hy
  rw [band_image W p hv] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  rw [inverse W p hv _ ht]
  exact (levels hv).symm_apply_apply t

end Crossings.PrescriptionBridge
