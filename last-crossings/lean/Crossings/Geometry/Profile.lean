module
public import Crossings.Geometry.Finite
public import Crossings.Geometry.Limits

/-! The Lipschitz limit profile. The choice of dates realizing a time is immaterial. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


theorem ht_scaled_dist (x i j : ℕ) {a : ℝ} (ha : 0 < a) :
    dist (ht x i / a) (ht x j / a) ≤ Real.log 2 * dist ((i:ℝ)/a) ((j:ℝ)/a) := by
  rw [Real.dist_eq,Real.dist_eq,← sub_div,← sub_div,abs_div,abs_div,abs_of_pos ha,
    ← mul_div_assoc]
  simpa only [Real.dist_eq] using div_le_div_of_nonneg_right (ht_dist x i j) ha.le

theorem scaled_rates (x : ℕ) {i j : ℕ} {a : ℝ} (ha : 0 < a) (hij : i ≤ j) :
    -Real.log 2 * ((j:ℝ)/a-i/a) ≤ ht x j / a - ht x i / a ∧
    ht x j / a - ht x i / a ≤ Real.log (3/2) * ((j:ℝ)/a-i/a) := by
  simp_rw [← sub_div,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (rates x hij).1 ha.le,
    div_le_div_of_nonneg_right (rates x hij).2 ha.le⟩


theorem low_le {p : ℝ → ℝ} (hp : Continuous p) {a b u : ℝ} (hu : u ∈ Icc a b) :
    low p a b ≤ p u :=
  csInf_le (isCompact_Icc.image hp).bddBelow (mem_image_of_mem _ hu)

theorem le_low {p : ℝ → ℝ} {a b z : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, z ≤ p u) : z ≤ low p a b :=
  le_csInf ((nonempty_Icc.mpr hab).image p) (by rintro _ ⟨u,hu,rfl⟩; exact h u hu)

theorem low_mono {p : ℝ → ℝ} (hp : Continuous p) {a b c d : ℝ} (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) : low p a b ≤ low p c d :=
  le_low hcd (fun _ hu => low_le hp ⟨hac.trans hu.1,hu.2.trans hdb⟩)

theorem low_const {p : ℝ → ℝ} (a : ℝ) : low p a a = p a := by
  simp [low]

theorem low_mem {p : ℝ → ℝ} (hp : Continuous p) {a b : ℝ} (hab : a ≤ b) :
    ∃ u ∈ Icc a b, low p a b = p u := by
  obtain ⟨z,hz⟩ := (isCompact_Icc.image hp).exists_isLeast ((nonempty_Icc.mpr hab).image _)
  obtain ⟨u,hu,eq⟩ := hz.1
  exact ⟨u,hu,hz.csInf_eq.trans eq.symm⟩

namespace Window
variable (W : Window U H J x)
include W

theorem ht_lim {i : ℕ → ℕ} (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n) :
    Tendsto (fun n => ht (x n) (i n) / H n) U
      (𝓝 (limUnder (U : Filter ℕ) (fun n => ht (x n) (i n) / H n))) := by
  apply ultra_sandwich (tendsto_const_nhds (x := (0:ℝ)))
    (W.initial.add (W.duration.const_mul (Real.log (3/2))))
  filter_upwards [hi,W.grow_pos] with n hn g
  refine ⟨div_nonneg (ht_nonneg _ _) g.le,?_⟩
  have hb := (scaled_rates (x n) g (Nat.zero_le (i n))).2
  rw [Nat.cast_zero,zero_div,sub_zero] at hb
  have ht : (i n : ℝ) / H n ≤ J n / H n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) g.le
  linarith [mul_le_mul_of_nonneg_left ht log_rate_pos.le]

theorem p_date (t : ℝ) :
    Tendsto (fun n => ht (x n) (W.date t n) / H n) U (𝓝 (W.p t)) :=
  W.ht_lim (Eventually.of_forall (W.date_le t))

theorem p_lim {i : ℕ → ℕ} {t : ℝ} (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n)
    (lim : Lim U H i t) : Tendsto (fun n => ht (x n) (i n) / H n) U (𝓝 (W.p t)) := by
  have h := W.ht_lim hi
  have d := W.date_lim (W.lim_mem hi lim)
  have he := le_of_tendsto_of_tendsto (h.dist (W.p_date t))
    ((lim.dist d).const_mul (Real.log 2))
    (by filter_upwards [W.grow_pos] with n hn; exact ht_scaled_dist _ _ _ hn)
  rw [dist_self,mul_zero,dist_le_zero] at he
  exact he ▸ h

theorem p_nonneg (t : ℝ) : 0 ≤ W.p t := by
  apply ge_of_tendsto (W.p_date t)
  filter_upwards [W.grow_pos] with n hn
  exact div_nonneg (ht_nonneg _ _) hn.le

theorem p_zero : W.p 0 = W.p₀ :=
  tendsto_nhds_unique (W.p_lim (Eventually.of_forall (fun n => Nat.zero_le (J n)))
    (W.lim_const 0)) W.initial

theorem p_end : Tendsto (fun n => ht (x n) (J n) / H n) U (𝓝 W.θ) :=
  W.p_lim (Eventually.of_forall (fun _ => le_rfl)) W.duration

theorem p_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W.T) :
    -Real.log 2 * (b-a) ≤ W.p b - W.p a ∧
    W.p b - W.p a ≤ Real.log (3/2)*(b-a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  have la := W.date_lim ⟨ha,hab.trans hb⟩
  have lb := W.date_lim ⟨ha.trans hab,hb⟩
  have hl := W.lim_lt la lb hlt
  constructor
  · apply le_of_tendsto_of_tendsto ((lb.sub la).const_mul (-Real.log 2))
      ((W.p_date b).sub (W.p_date a))
    filter_upwards [hl,W.grow_pos] with n hn g
    exact (scaled_rates _ g hn.le).1
  · apply le_of_tendsto_of_tendsto ((W.p_date b).sub (W.p_date a))
      ((lb.sub la).const_mul (Real.log (3/2)))
    filter_upwards [hl,W.grow_pos] with n hn g
    exact (scaled_rates _ g hn.le).2

theorem p_dist (s t : ℝ) :
    dist (W.p s) (W.p t) ≤
    Real.log 2 * dist (min W.T (max s 0)) (min W.T (max t 0)) := by
  apply le_of_tendsto_of_tendsto ((W.p_date s).dist (W.p_date t))
    (((W.date_lim_all s).dist (W.date_lim_all t)).const_mul (Real.log 2))
  filter_upwards [W.grow_pos] with n hn
  exact ht_scaled_dist _ _ _ hn

theorem p_cont : Continuous W.p := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun s : ℝ => Real.log 2 *
      dist (min W.T (max s 0)) (min W.T (max t 0))) := by fun_prop
  have lv := hc.tendsto t
  simp only [dist_self,mul_zero] at lv
  exact Tendsto.squeeze tendsto_const_nhds lv (fun _ => dist_nonneg) (fun s => W.p_dist s t)

theorem low_lim {i j : ℕ → ℕ} {a b : ℝ}
    (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i a) (lj : Lim U H j b) :
    Tendsto (fun n => sInf (ht (x n) '' Icc (i n) (j n)) / H n) U
      (𝓝 (low W.p a b)) := by
  have choose_min : ∀ n, ∃ k, i n ≤ j n → k ∈ Icc (i n) (j n) ∧
      ht (x n) k = sInf (ht (x n) '' Icc (i n) (j n)) := by
    intro n
    by_cases h : i n ≤ j n
    · obtain ⟨k,hk,he⟩ := ht_min (x n) h
      exact ⟨k,fun _ => ⟨hk,he⟩⟩
    · exact ⟨0,fun l => False.elim (h l)⟩
  choose k hk using choose_min
  have hkm := hi.mono (fun n h => hk n h.1)
  have hkl := hi.mono (fun n h => (hk n h.1).1.2.trans h.2)
  let t := limUnder (U : Filter ℕ) (fun n => (k n:ℝ)/H n)
  have lk : Lim U H k t := W.lim_under k hkl
  have lt : t ∈ Icc a b :=
    ⟨W.lim_mono li lk (hkm.mono (fun _ h => h.1.1)),
     W.lim_mono lk lj (hkm.mono (fun _ h => h.1.2))⟩
  have lp := W.p_lim hkl lk
  have ab := lt.1.trans lt.2
  have ha := (W.lim_mem (hi.mono (fun _ h => h.1.trans h.2)) li).1
  have hb := (W.lim_mem (hi.mono (fun _ h => h.2)) lj).2
  have eq : low W.p a b = W.p t := by
    apply le_antisymm (low_le W.p_cont lt)
    apply le_low ab
    intro s hs
    let d (n : ℕ) := max (i n) (min (j n) (W.date s n))
    have hd : ∀ᶠ n in (U : Filter ℕ), d n ∈ Icc (i n) (j n) :=
      hi.mono (fun _ h => ⟨le_max_left _ _,max_le h.1 (min_le_left _ _)⟩)
    have dj : ∀ᶠ n in (U : Filter ℕ), d n ≤ J n :=
      (hd.and hi).mono (fun _ h => h.1.2.trans h.2.2)
    have ls := W.date_lim (t := s) ⟨ha.trans hs.1,hs.2.trans hb⟩
    have ld : Lim U H d s := by
      simpa only [min_eq_right hs.2,max_eq_right hs.1] using W.lim_max li (W.lim_min lj ls)
    apply le_of_tendsto_of_tendsto lp (W.p_lim dj ld)
    filter_upwards [hd,hkm,W.grow_pos] with n hn hm g
    rw [hm.2]
    exact div_le_div_of_nonneg_right (ht_min_le _ hn) g.le
  rw [eq]
  apply lp.congr'
  filter_upwards [hkm] with n hm
  rw [hm.2]

theorem h₀_nonneg : 0 ≤ W.h₀ := le_low W.T_nonneg (fun t _ => W.p_nonneg t)

theorem h₀_le {t : ℝ} (ht : t ∈ Icc 0 W.T) : W.h₀ ≤ W.p t := low_le W.p_cont ht

theorem h₀_le_θ : W.h₀ ≤ W.θ := W.h₀_le ⟨W.T_nonneg,le_rfl⟩

theorem band_pos {h : ℝ} (hh : h ∈ W.band) : 0 < h := W.h₀_nonneg.trans_lt hh.1

theorem h₀_lim :
    Tendsto (fun n => sInf (ht (x n) '' Icc 0 (J n)) / H n) U (𝓝 W.h₀) :=
  W.low_lim (Eventually.of_forall (fun _ => ⟨Nat.zero_le _,le_rfl⟩)) (W.lim_const 0) W.duration

end Window
end Crossings.Geometry
