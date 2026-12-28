module
public import Crossings.Geometry.Basic

/-! Elementary convergence facts for the arbitrary common scale in §4. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}

theorem ultra_bound {f : ℕ → ℝ} {A B : ℝ}
    (h : ∀ᶠ n in (U : Filter ℕ), f n ∈ Icc A B) :
    Tendsto f U (𝓝 (limUnder (U : Filter ℕ) f)) := by
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact h :
      (↑(U.map f) : Filter ℝ) ≤ 𝓟 (Icc A B))
  exact tendsto_nhds_limUnder ⟨a,by rwa [Ultrafilter.coe_map] at ha⟩

theorem ultra_sandwich {f g h : ℕ → ℝ} {a b : ℝ}
    (lf : Tendsto f U (𝓝 a)) (lh : Tendsto h U (𝓝 b))
    (bound : ∀ᶠ n in (U : Filter ℕ), f n ≤ g n ∧ g n ≤ h n) :
    Tendsto g U (𝓝 (limUnder (U : Filter ℕ) g)) := by
  apply ultra_bound (A := a-1) (B := b+1)
  filter_upwards [bound,lf.eventually (lt_mem_nhds (show a-1 < a by linarith)),
    lh.eventually (gt_mem_nhds (show b < b+1 by linarith))] with n hn hl hr
  exact ⟨hl.le.trans hn.1,hn.2.trans hr.le⟩

namespace Window
variable (W : Window U H J x)
include W

theorem grow_pos : ∀ᶠ n in (U : Filter ℕ), 0 < H n :=
  W.grow.eventually (eventually_gt_atTop 0)

theorem T_nonneg : 0 ≤ W.T := by
  apply ge_of_tendsto W.duration
  filter_upwards [W.grow_pos] with n h
  exact div_nonneg (Nat.cast_nonneg _) h.le

theorem lim_under (i : ℕ → ℕ) (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n) :
    Lim U H i (limUnder (U : Filter ℕ) (fun n => (i n : ℝ) / H n)) := by
  apply ultra_sandwich (tendsto_const_nhds (x := (0:ℝ))) W.duration
  filter_upwards [hi,W.grow_pos] with n hn g
  exact ⟨div_nonneg (Nat.cast_nonneg _) g.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hn) g.le⟩

theorem lim_mem {i : ℕ → ℕ} {t : ℝ}
    (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n) (lim : Lim U H i t) :
    t ∈ Icc 0 W.T := by
  constructor
  · apply ge_of_tendsto lim
    filter_upwards [W.grow_pos] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · apply le_of_tendsto_of_tendsto lim W.duration
    filter_upwards [hi,W.grow_pos] with n hn g
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) g.le

theorem lim_mono {i j : ℕ → ℕ} {s t : ℝ} (li : Lim U H i s)
    (lj : Lim U H j t) (hij : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n) : s ≤ t := by
  apply le_of_tendsto_of_tendsto li lj
  filter_upwards [hij,W.grow_pos] with n h g
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) g.le

theorem lim_lt {i j : ℕ → ℕ} {s t : ℝ} (li : Lim U H i s)
    (lj : Lim U H j t) (hst : s < t) : ∀ᶠ n in (U : Filter ℕ), i n < j n := by
  filter_upwards [li.eventually_lt lj hst,W.grow_pos] with n h g
  exact_mod_cast (div_lt_div_iff_of_pos_right g).mp h

omit W in
theorem lim_add {i j : ℕ → ℕ} {s t : ℝ} (li : Lim U H i s)
    (lj : Lim U H j t) : Lim U H (fun n => i n + j n) (s+t) := by
  simp_rw [Lim, Nat.cast_add, add_div]
  exact li.add lj

theorem lim_succ {i : ℕ → ℕ} {s : ℝ} (li : Lim U H i s) :
    Lim U H (fun n => i n + 1) s := by
  have lc : Lim U H (fun _ => 1) 0 := by
    simp_rw [Lim, Nat.cast_one, one_div]
    exact W.grow.inv_tendsto_atTop
  simpa using lim_add li lc

theorem lim_min {i j : ℕ → ℕ} {s t : ℝ} (li : Lim U H i s)
    (lj : Lim U H j t) : Lim U H (fun n => min (i n) (j n)) (min s t) := by
  apply (li.min lj).congr'
  filter_upwards [W.grow_pos] with n h
  rw [Nat.cast_min,min_div_div_right h.le]

theorem lim_max {i j : ℕ → ℕ} {s t : ℝ} (li : Lim U H i s)
    (lj : Lim U H j t) : Lim U H (fun n => max (i n) (j n)) (max s t) := by
  apply (li.max lj).congr'
  filter_upwards [W.grow_pos] with n h
  rw [Nat.cast_max,max_div_div_right h.le]

theorem date_le (t : ℝ) (n : ℕ) : W.date t n ≤ J n := min_le_left _ _

theorem floor_lim (t : ℝ) : Lim U H (fun n => ⌊t * H n⌋₊) (max t 0) := by
  have lc : Tendsto (fun n => max t 0 - (H n)⁻¹) U (𝓝 (max t 0)) := by
    simpa using (tendsto_const_nhds (x := max t 0)).sub W.grow.inv_tendsto_atTop
  apply Tendsto.squeeze' lc tendsto_const_nhds
  · filter_upwards [W.grow_pos] with n h
    rw [le_div_iff₀ h,sub_mul,inv_mul_cancel₀ h.ne',max_mul_of_nonneg _ _ h.le,zero_mul]
    apply sub_le_iff_le_add.mpr
    exact max_le (Nat.lt_floor_add_one _).le (by positivity)
  · filter_upwards [W.grow_pos] with n h
    rw [div_le_iff₀ h,max_mul_of_nonneg _ _ h.le,zero_mul]
    by_cases m : 0 ≤ t * H n
    · exact (Nat.floor_le m).trans (le_max_left _ _)
    · rw [Nat.floor_of_nonpos (le_of_not_ge m),Nat.cast_zero]
      exact le_max_right _ _

theorem date_lim_all (t : ℝ) : Lim U H (W.date t) (min W.T (max t 0)) :=
  W.lim_min W.duration (W.floor_lim t)

theorem date_lim {t : ℝ} (ht : t ∈ Icc 0 W.T) : Lim U H (W.date t) t := by
  simpa only [max_eq_left ht.1,min_eq_right ht.2] using W.date_lim_all t

theorem lim_const (m : ℕ) : Lim U H (fun _ => m) 0 := by
  simpa only [Lim,div_eq_mul_inv,mul_zero,Pi.inv_apply] using W.grow.inv_tendsto_atTop.const_mul (m : ℝ)

omit W in
theorem lim_sub {i j : ℕ → ℕ} {s t : ℝ} (li : Lim U H i s)
    (lj : Lim U H j t) (hij : ∀ᶠ n in (U : Filter ℕ), j n ≤ i n) :
    Lim U H (fun n => i n - j n) (s-t) := by
  apply (li.sub lj).congr'
  filter_upwards [hij] with n h
  rw [Nat.cast_sub h,sub_div]

theorem scale_lim (a : ℝ) : Tendsto (fun n => a * H n / H n) U (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [W.grow_pos] with n h
  rw [mul_div_cancel_right₀ _ h.ne']

theorem tendsto_pos_top {f : ℕ → ℝ} {a : ℝ}
    (lim : Tendsto (fun n => f n / H n) U (𝓝 a)) (h : 0 < a) :
    Tendsto f U atTop := by
  apply (lim.pos_mul_atTop h W.grow).congr'
  filter_upwards [W.grow_pos] with n g
  rw [div_mul_cancel₀ _ g.ne']

end Window
end Crossings.Geometry
