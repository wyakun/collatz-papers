module
public import Crossings.Geometry.Profile

/-! Crossing dates, suffix minima and robustness under changes of thresholds. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


namespace Window
variable (W : Window U H J x)
include W

theorem I_le (h : ℝ) (n : ℕ) : W.I h n ≤ J n := last_le _ _ _

theorem I_mono {c d : ℝ} (hc : c ≤ d) :
    ∀ᶠ n in (U : Filter ℕ), W.I c n ≤ W.I d n := by
  filter_upwards [W.grow_pos] with n g
  exact last_mono _ _ (mul_le_mul_of_nonneg_right hc g.le)

theorem I_last {h : ℝ} (hh : h ∈ W.band) : ∀ᶠ n in (U : Filter ℕ),
    W.I h n < J n ∧ IsGreatest {i | i ≤ J n ∧ ht (x n) i ≤ h * H n} (W.I h n) := by
  filter_upwards [W.h₀_lim.eventually_lt (W.scale_lim h) hh.1,
    (W.scale_lim h).eventually_lt W.p_end hh.2,W.grow_pos] with n lower upper g
  obtain ⟨k,hk,he⟩ := ht_min (x n) (Nat.zero_le (J n))
  have hm := ((div_lt_div_iff_of_pos_right g).mp lower).le
  have hv := (div_lt_div_iff_of_pos_right g).mp upper
  rw [← he] at hm
  have cut : ht (x n) (W.I h n) ≤ h * H n := last_mem hk.2 hm
  refine ⟨lt_of_le_of_ne (W.I_le h n) ?_,⟨W.I_le _ _,cut⟩,fun i hi => le_last _ hi.1 hi.2⟩
  intro e
  rw [e] at cut
  exact (not_lt.mpr cut) hv

theorem after_I (h : ℝ) (n : ℕ) {j : ℕ} (lt : W.I h n < j) (le : j ≤ J n) :
    h * H n < ht (x n) j := by
  by_contra! m
  exact (not_le.mpr lt) (le_last _ le m)

theorem I_close {h : ℝ} (hh : h ∈ W.band) : ∀ᶠ n in (U : Filter ℕ),
    h * H n - Real.log (3/2) < ht (x n) (W.I h n) ∧
    ht (x n) (W.I h n) ≤ h * H n ∧ step^[W.I h n] (x n) % 2 = 1 := by
  filter_upwards [W.I_last hh] with n hn
  let i := W.I h n
  have lo : ht (x n) i ≤ h * H n := hn.2.1.2
  have hi := W.after_I h n (Nat.lt_succ_self i) hn.1
  refine ⟨by linarith [(step_rates (x n) i).2],lo,?_⟩
  have increased := lo.trans_lt hi
  unfold ht at increased
  rw [iterate_succ_apply'] at increased
  let y := step^[i] (x n)
  by_contra hodd
  have decr : step y ≤ y := by
    change y % 2 ≠ 1 at hodd
    rw [step]
    split <;> omega
  exact (not_le.mpr increased) (Real.log_le_log (by positivity)
    (add_le_add_left (by exact_mod_cast decr) _))

theorem I_lim (h : ℝ) : Lim U H (W.I h) (W.q h) :=
  W.lim_under (W.I h) (Eventually.of_forall (W.I_le h))

theorem q_mem (h : ℝ) : W.q h ∈ Icc 0 W.T :=
  W.lim_mem (Eventually.of_forall (W.I_le h)) (W.I_lim h)

theorem q_mono : Monotone W.q :=
  fun _ _ h => W.lim_mono (W.I_lim _) (W.I_lim _) (W.I_mono h)

theorem p_q {h : ℝ} (hh : h ∈ W.band) : W.p (W.q h) = h := by
  have post := W.p_lim ((W.I_last hh).mono (fun _ h => Nat.succ_le_of_lt h.1))
    (W.lim_succ (W.I_lim h))
  have pre := W.p_lim (Eventually.of_forall (W.I_le h)) (W.I_lim h)
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto pre (W.scale_lim h)
    filter_upwards [W.I_last hh,W.grow_pos] with n hn g
    exact div_le_div_of_nonneg_right hn.2.1.2 g.le
  · apply le_of_tendsto_of_tendsto (W.scale_lim h) post
    filter_upwards [W.I_last hh,W.grow_pos] with n hn g
    exact div_le_div_of_nonneg_right (W.after_I h n (Nat.lt_succ_self _) hn.1).le g.le

theorem q_strict : StrictMonoOn W.q W.band := by
  intro c hc d hd h
  apply lt_of_le_of_ne (W.q_mono h.le)
  intro e
  exact h.ne ((W.p_q hc).symm.trans ((congrArg W.p e).trans (W.p_q hd)))

theorem q_gain {c d : ℝ} (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d) :
    d-c ≤ Real.log (3/2)*(W.q d-W.q c) := by
  have p := (W.p_slope (W.q_mem c).1 (W.q_mono h) (W.q_mem d).2).2
  rwa [W.p_q hc,W.p_q hd] at p

theorem after_q {h t : ℝ} (hle : W.q h < t) (ht : t ≤ W.T) : h ≤ W.p t := by
  have lim := W.date_lim ⟨(W.q_mem h).1.trans hle.le,ht⟩
  apply le_of_tendsto_of_tendsto (W.scale_lim h) (W.p_date t)
  filter_upwards [W.lim_lt (W.I_lim h) lim hle,W.grow_pos] with n hn g
  exact div_le_div_of_nonneg_right (W.after_I h n hn (W.date_le t n)).le g.le

theorem low_q {h : ℝ} (hh : h ∈ W.band) {r : ℝ} (hl : W.q h ≤ r) (hr : r ≤ W.T) :
    low W.p (W.q h) r = h := by
  apply le_antisymm
  · exact (low_le W.p_cont ⟨le_rfl,hl⟩).trans_eq (W.p_q hh)
  · apply le_low hl
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · exact (congrArg W.p e ▸ W.p_q hh).ge
    · exact W.after_q e (ht.2.trans hr)

theorem last_lim {h : ℝ} (_hh : h ∈ W.band) (hc : ContinuousAt W.q h)
    {v : ℕ → ℝ} (lv : Tendsto (fun n => v n / H n) U (𝓝 h)) :
    Lim U H (fun n => last (x n) (J n) (v n)) (W.q h) := by
  let i n := last (x n) (J n) (v n)
  let t := limUnder (U : Filter ℕ) (fun n => (i n:ℝ) / H n)
  have li : Lim U H i t := W.lim_under i (Eventually.of_forall (fun _ => last_le _ _ _))
  have ht : W.q h = t := by
    apply le_antisymm
    · apply le_of_tendsto (hc.continuousWithinAt (s := Iio h))
      filter_upwards [self_mem_nhdsWithin] with c hch
      apply W.lim_mono (W.I_lim c) li
      filter_upwards [(W.scale_lim c).eventually_lt lv hch,W.grow_pos] with n hn g
      exact last_mono _ _ ((div_lt_div_iff_of_pos_right g).mp hn).le
    · apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi h))
      filter_upwards [self_mem_nhdsWithin] with d hhd
      apply W.lim_mono li (W.I_lim d)
      filter_upwards [lv.eventually_lt (W.scale_lim d) hhd,W.grow_pos] with n hn g
      exact last_mono _ _ ((div_lt_div_iff_of_pos_right g).mp hn).le
  exact ht.symm ▸ li

/-- Pick any intermediate date, then move by a signed o(H) number of
steps, staying in the window. The thresholds need only converge after
division by the scale. -/
def RobustDate (_ : Window U H J x) (h : ℝ) (i : ℕ → ℕ) : Prop :=
  ∃ (v w : ℕ → ℝ) (j : ℕ → ℕ),
    Tendsto (fun n => v n / H n) U (𝓝 h) ∧ Tendsto (fun n => w n / H n) U (𝓝 h) ∧
    (∀ᶠ n in (U : Filter ℕ), last (x n) (J n) (v n) ≤ j n ∧
        j n ≤ last (x n) (J n) (w n) ∧ i n ≤ J n) ∧
    Tendsto (fun n => ((i n:ℝ) - j n) / H n) U (𝓝 0)

theorem robust_iff {h : ℝ} (hh : h ∈ W.band) (hc : ContinuousAt W.q h) (i : ℕ → ℕ) :
    W.RobustDate h i ↔ (∀ᶠ n in (U : Filter ℕ), i n ≤ J n) ∧ Lim U H i (W.q h) := by
  constructor
  · rintro ⟨v,w,j,lv,lw,hj,hmove⟩
    have lj : Lim U H j (W.q h) := by
      apply Tendsto.squeeze' (W.last_lim hh hc lv) (W.last_lim hh hc lw)
      · filter_upwards [W.grow_pos,hj] with n g hn
        exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1) g.le
      · filter_upwards [W.grow_pos,hj] with n g hn
        exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2.1) g.le
    refine ⟨hj.mono (fun _ m => m.2.2),?_⟩
    have l := hmove.add lj
    simpa only [Lim,zero_add,sub_div,sub_add_cancel] using l
  · rintro ⟨hi,li⟩
    refine ⟨_,_,W.I h,W.scale_lim h,W.scale_lim h,hi.mono (fun _ m => ⟨le_rfl,le_rfl,m⟩),?_⟩
    simpa only [sub_self,sub_div] using li.sub (W.I_lim h)

theorem robust_order {S : ℝ → ℝ → Prop} {c d : ℝ} (hc : c ∈ W.G S)
    (hd : d ∈ W.G S) (hcd : c < d) {i j : ℕ → ℕ}
    (hi : W.RobustDate c i) (hj : W.RobustDate d j) :
    ∀ᶠ n in (U : Filter ℕ), i n < j n :=
  W.lim_lt ((W.robust_iff hc.1 hc.2.2 _).mp hi).2
    ((W.robust_iff hd.1 hd.2.2 _).mp hj).2 (W.q_strict hc.1 hd.1 hcd)

end Window
end Crossings.Geometry
