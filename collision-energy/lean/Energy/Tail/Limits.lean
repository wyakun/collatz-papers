module

public import Energy.Tail.Translation
public import Energy.Tail.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Energy.Moment.Upgrade

@[expose] public section

/-! The centered, capped critical moment has a finite constant term.
The one-sided maximum principle replaces an integral renewal argument. -/

namespace Energy.Height
noncomputable section
open Filter Topology Real

def finitePart := limsup residual atTop

theorem residual_step (hm : Mixing) (hp : PairMoment) (s : ℝ) :
    Tendsto (shiftDiff s residual) atTop (𝓝 0) := by
  have h := (fixed_difference hm hp s).sub_const (alpha*s)
  rw [sub_self] at h
  apply h.congr
  intro x
  unfold shiftDiff residual; ring

lemma mesh (hm : Mixing) (hp : PairMoment) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ t, y-b ≤ t → t ≤ y → residual t ≤ residual y + ε := by
  have ha := alpha_pos hm hp
  let d := ε/(2*alpha)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (b/d)
  have he : ∀ᶠ y : ℝ in atTop, ∀ k ∈ Finset.range N,
      shiftDiff (-((k:ℝ)*d)) residual y < ε/2 :=
    (Finset.eventually_all _).mpr fun k _ =>
      (residual_step hm hp _).eventually_lt_const (half_pos hε)
  filter_upwards [he] with y hy
  intro t ht hu
  let k := ⌊(y-t)/d⌋₊
  have hk : (k:ℝ) ≤ (y-t)/d := Nat.floor_le (div_nonneg (sub_nonneg.mpr hu) hd.le)
  have hl : (y-t)/d < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : k < N := by
    have hm' : (k:ℝ) < N :=
      (hk.trans (div_le_div_of_nonneg_right (by linarith : y-t ≤ b) hd.le)).trans_lt hN
    exact_mod_cast hm'
  have h2 := hy k (Finset.mem_range.mpr h1)
  have h3 := fixed_mono hm (by linarith [(le_div_iff₀ hd).mp hk] : t ≤ y + -(k*d))
  have h4 := mul_le_mul_of_nonneg_left
    (show y + -(k*d) - t ≤ d by linarith [(div_lt_iff₀ hd).mp hl]) ha.le
  have h5 : alpha*d = ε/2 := by unfold d; field_simp
  unfold shiftDiff residual at *
  linarith

lemma all_later (hm : Mixing) (hp : PairMoment) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ t, y ≤ t → residual t ≤ residual y + ε := by
  obtain ⟨C,_,hc⟩ := bounded_residual hm hp
  filter_upwards [mesh hm hp hε,eventually_ge_atTop b] with y h1 h2
  exact half_line (fun t ht => (abs_le.mp (hc t (by linarith))).2)
    h1 (fun t _ => residual_sign hm hp t)

theorem constant_limit (hm : Mixing) (hp : PairMoment) :
    Tendsto residual atTop (𝓝 finitePart) := by
  obtain ⟨C,_,hc⟩ := bounded_residual hm hp
  have hb : IsBoundedUnder (· ≤ ·) atTop residual :=
    ⟨C,(eventually_ge_atTop 0).mono fun t ht => (abs_le.mp (hc t ht)).2⟩
  have hu : IsBoundedUnder (· ≥ ·) atTop residual :=
    ⟨-C,(eventually_ge_atTop 0).mono fun t ht => (abs_le.mp (hc t ht)).1⟩
  refine tendsto_order.mpr ⟨?_,fun _ h => eventually_lt_of_limsup_lt h hb⟩
  intro z hz
  filter_upwards [all_later hm hp (half_pos (sub_pos.mpr hz))] with x hx
  have hh : finitePart ≤ residual x + (finitePart-z)/2 :=
    limsup_le_of_le hu.isCoboundedUnder_le ((eventually_ge_atTop x).mono hx)
  linarith

end
end Energy.Height

/-! The two adjacent logarithmic intervals squeeze the strict tail,
even if a finite array has atoms exactly at the chosen cutoff. -/

namespace Energy.Height
noncomputable section
open Filter Topology Real

def kappa := alpha/2

lemma squeeze_width {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧
      (exp (2*h)-1)*(kappa-ε) < alpha*h ∧
      alpha*h < (1-exp (-(2*h)))*(kappa+ε) := by
  have h1 := ((hasDerivAt_id (0:ℝ)).const_mul 2).exp
  have h2 := ((hasDerivAt_id (0:ℝ)).const_mul 2).neg.exp
  simp only [id, Pi.neg_apply, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at h1 h2
  have hu := h1.tendsto_slope_zero_right.mul_const (kappa-ε)
  have hv := h2.tendsto_slope_zero_right.neg.mul_const (kappa+ε)
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨h,hp,hf,hg⟩ := (ht.and ((hu.eventually_lt_const
    (show 2*(kappa-ε)<alpha by unfold kappa;linarith)).and (hv.eventually_const_lt
    (show alpha < -(-2)*(kappa+ε) by unfold kappa;linarith)))).exists
  simp only [zero_add,mul_zero,neg_zero,Real.exp_zero,smul_eq_mul] at hf hg
  refine ⟨h,hp,?_,?_⟩
  · field_simp at hf
    rw [mul_comm h 2] at hf
    linarith
  field_simp at hg
  rw [mul_comm h 2] at hg
  linarith

lemma window_squeeze (n : ℕ) (x : ℝ) {h : ℝ} (hp : 0 < h) :
    (1-exp (-(2*h)))*((exp x)^2 * exceed n (exp x)) ≤ window n x - window n (x-h) ∧
    window n (x+h) - window n x ≤ (exp (2*h)-1)*((exp x)^2 * exceed n (exp x)) := by
  have h1 := (layer_mean n (exp_pos (x-h)).le
    (Real.exp_le_exp.mpr (sub_le_self x hp.le))).1
  have h2 := (layer_mean n (exp_pos x).le
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hp.le))).2
  constructor
  · apply le_trans _ h1
    rw [Real.exp_sub,Real.exp_neg,show (2:ℝ)*h=h+h by ring,Real.exp_add]
    exact le_of_eq (by field_simp)
  apply h2.trans
  rw [Real.exp_add,show (2:ℝ)*h=h+h by ring,Real.exp_add]
  exact le_of_eq (by ring)

end
end Energy.Height

/-! The critical tail, in finite-cutoff order, derived rather than assumed. -/

namespace Energy.Height
noncomputable section
open Filter Topology Real

lemma tail_log (hm : Mixing) (hp : PairMoment) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      |(exp x)^2 * exceed n (exp x) - kappa| ≤ ε := by
  obtain ⟨h,hp',h1,h2⟩ := squeeze_width he
  have hf := fixed_difference hm hp h
  have hg := hf.comp (shift_top (-h))
  have hL : 0 < exp (2*h)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hR : 0 < 1-exp (-(2*h)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity)))
  filter_upwards [hf.eventually_const_lt h1,hg.eventually_lt_const h2] with x hx hy
  change shiftDiff h fixed (x-h) < _ at hy
  rw [shiftDiff,sub_add_cancel] at hy
  have hr := (fixed_limit hm (x+h)).sub (fixed_limit hm x)
  have hl := (fixed_limit hm x).sub (fixed_limit hm (x-h))
  filter_upwards [hr.eventually_const_lt hx,hl.eventually_lt_const hy] with n hn hn'
  obtain ⟨hu,hv⟩ := window_squeeze n x hp'
  have ht := lt_of_mul_lt_mul_left (hn.trans_le hv) hL.le
  have hs := lt_of_mul_lt_mul_left (hu.trans_lt hn') hR.le
  rw [abs_le]; constructor <;> linarith

theorem critical_tail (hm : Mixing) : CriticalTail kappa := by
  have hp := pairMoment_of_mixing hm
  refine ⟨half_pos (alpha_pos hm hp),fun ε he => ?_⟩
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually
    (tail_log hm hp he)] with t ht h
  rwa [Real.exp_log ht] at h

theorem exact_slope : slope = 2 * drift * kappa := by
  rw [kappa]
  linarith [alpha_drift]

end
end Energy.Height
