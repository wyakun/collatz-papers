module

public import Collatz.Oscillation.Tail

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ε l r : ℝ} {s : Finset ℕ}

/-- Two-sided bounds as the covering scale goes to zero from above. -/
def OrderAtZero (f g : ℝ → ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ ε in 𝓝[>] 0, 0 < g ε ∧ c*g ε ≤ f ε ∧ f ε ≤ C*g ε

def powerScale (ε : ℝ) := ε ^ (-(2/3) : ℝ)

def logScale (ε : ℝ) := log (1/ε)

lemma powerScale_eq (he : 0 < ε) :
    powerScale ε * √(powerScale ε) = ε⁻¹ := by
  rw [powerScale,sqrt_eq_rpow,← rpow_mul he.le,← rpow_add he,
    show -(2/3:ℝ) + -(2/3)*(1/2) = -1 by norm_num,rpow_neg he.le,rpow_one]

lemma powerScale_grows : Tendsto powerScale (𝓝[>] 0) atTop := by
  apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
    tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : 0 < x := hx
  rw [Function.comp_apply,powerScale,rpow_neg h.le,inv_rpow h.le]

lemma logScale_grows : Tendsto logScale (𝓝[>] 0) atTop := by
  unfold logScale
  simpa only [one_div,Function.comp_def] using
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

lemma power_lower {c : ℝ} (he : 0 < ε) (hc : 0 < c) (hc' : c ≤ 1)
    (hl : c < l) (hb : ∀ i, l*decay i ≤ jumps 2 i) :
    ⌊c * powerScale ε⌋₊ ≤ number (limits 2) ε := by
  let L := powerScale ε
  have hL : 0 < L := by unfold L powerScale; positivity
  have heq : ε * (L * √L) = 1 := by rw [show L*√L = _ from powerScale_eq he,mul_inv_cancel₀ he.ne']
  rw [← card_range ⌊c * powerScale ε⌋₊]
  apply lower_number le_rfl he
  intro i hi
  have hu : (i:ℝ)+1 ≤ c*L := by
    have hi' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (mem_range.mp hi))
    rw [Nat.cast_succ] at hi'
    exact hi'.trans (Nat.floor_le (by positivity))
  have hr : rt i ≤ √L := sqrt_le_sqrt (hu.trans (mul_le_of_le_one_left hL.le hc'))
  apply lt_of_lt_of_le _ (hb i)
  rw [decay,← mul_div_assoc,mul_one,lt_div_iff₀ (pow_pos (rt_pos _) _),pow_succ,rt_sq]
  calc
    _ ≤ ε * (c*L*√L) := mul_le_mul_of_nonneg_left
      (mul_le_mul hu hr (rt_pos _).le (by positivity)) he.le
    _ = c := by linear_combination c*heq
    _ < l := hl

lemma power_upper {u : ℝ} (he : 0 < ε) (hL : 1 ≤ powerScale ε) (hu : 0 < u)
    (hb : ∀ i, jumps 2 i ≤ u*decay i) :
    (number (limits 2) ε:ℝ) ≤ (2+6*u)*powerScale ε := by
  let L := powerScale ε
  have hp : 0 < L := zero_lt_one.trans_le hL
  let M := ⌊L⌋₊
  have hM : (M:ℝ) ≤ L := Nat.floor_le hp.le
  have hr : √L ≤ rt M := sqrt_le_sqrt (Nat.lt_floor_add_one L).le
  have hs : ∑' i, jumps 2 (i+M) ≤ u * (6 / √L) := by
    exact (((summable_nat_add_iff M).mpr (jumps_sum le_rfl)).tsum_le_tsum
      (fun i => hb _) (((summable_nat_add_iff M).mpr decay_sum).mul_left u)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left ((decay_tail M).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr)) hu.le)
  have ht : 6 / √L = 6*L*ε := by
    rw [div_eq_iff (by positivity)]
    have heq : ε * (L * √L) = 1 := by rw [show L*√L = _ from powerScale_eq he,mul_inv_cancel₀ he.ne']
    linear_combination -6*heq
  rw [ht] at hs
  apply le_of_mul_le_mul_right _ he
  apply (upper_number le_rfl he M).trans
  change _ ≤ (2+6*u)*L*ε
  have hh : (M:ℝ)+1 ≤ 2*L := by change 1 ≤ L at hL; linarith
  linarith [mul_le_mul_of_nonneg_right hh he.le]

theorem square_cover :
    OrderAtZero (fun ε => (number (limits 2) ε:ℝ)) powerScale := by
  obtain ⟨l,u,hl,hu,h⟩ := square_jump_bounds
  let c := min 1 (l/2)
  have hc : 0 < c := lt_min one_pos (half_pos hl)
  have hcl : c < l := (min_le_right _ _).trans_lt (half_lt_self hl)
  refine ⟨c/2,2+6*u,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,powerScale_grows.eventually (eventually_ge_atTop 1),
    (powerScale_grows.const_mul_atTop hc).eventually (eventually_ge_atTop 2)]
    with ε he hL hL'
  refine ⟨zero_lt_one.trans_le hL,?_,power_upper he hL hu (fun i => (h i).2)⟩
  have hN := power_lower he hc (min_le_left _ _) hcl (fun i => (h i).1)
  change 2 ≤ c * powerScale ε at hL'
  linarith [Nat.lt_floor_add_one (c * powerScale ε),Nat.cast_le (α := ℝ) |>.mpr hN]

lemma exp_logScale (he : 0 < ε) : exp (-logScale ε) = ε := by
  rw [logScale,exp_neg,exp_log (by positivity),one_div,inv_inv]

lemma log_lower {δ : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) (he : 0 < ε)
    (hc : 0 < l) (hl : -log l < logScale ε/2)
    (hb : ∀ i : ℕ, l*exp (-((i:ℝ)+1)*δ) ≤ jumps d i) :
    ⌊logScale ε/(2*δ)⌋₊ ≤ number (limits d) ε := by
  rw [← card_range ⌊logScale ε/(2*δ)⌋₊]
  apply lower_number hd he
  intro i hi
  have ht : 0 < logScale ε/(2*δ) := zero_lt_one.trans_le
    (Nat.floor_pos.mp ((Nat.zero_le _).trans_lt (mem_range.mp hi)))
  have hu : (i:ℝ)+1 ≤ logScale ε/(2*δ) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (mem_range.mp hi))
    rw [Nat.cast_succ] at hh
    exact hh.trans (Nat.floor_le ht.le)
  apply lt_of_lt_of_le _ (hb i)
  have hh := (le_div_iff₀ (by positivity)).mp hu
  calc
    ε = exp (-logScale ε) := (exp_logScale he).symm
    _ < exp (log l + -((i:ℝ)+1)*δ) := exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [exp_add,exp_log hc]

lemma log_upper {δ u : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) (he : 0 < ε)
    (hL : 1 ≤ logScale ε) (hu : 0 < u)
    (hb : ∀ M : ℕ, ∑' i, jumps d (i+M) ≤ u*exp (-(M:ℝ)*δ)) :
    (number (limits d) ε:ℝ) ≤ (1/δ+2+u)*logScale ε := by
  let M := ⌈logScale ε/δ⌉₊
  have hp := zero_lt_one.trans_le hL
  have hM : (M:ℝ) < logScale ε/δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have he' : logScale ε ≤ (M:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hu' := (hb M).trans (mul_le_mul_of_nonneg_left
    (show exp (-(M:ℝ)*δ) ≤ ε by
      rw [neg_mul]
      exact (exp_le_exp.mpr (neg_le_neg he')).trans_eq (exp_logScale he)) hu.le)
  apply le_of_mul_le_mul_right _ he
  apply (upper_number hd he M).trans
  have hh : (M:ℝ)+1+u ≤ (1/δ+2+u)*logScale ε := by
    rw [div_eq_mul_inv] at hM
    rw [one_div]
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hh he.le]

theorem higher_cover (hd : 3 ≤ d) :
    OrderAtZero (fun ε => (number (limits d) ε:ℝ)) logScale := by
  obtain ⟨l,u,hl,hu,hb,hc⟩ := exponential_bounds hd
  have hδ := gap_positive hd
  let D := rate 2-rate d+2
  have hp : 0 < D := by unfold D; linarith
  have hd₂ : 2 ≤ d := by omega
  refine ⟨1/(4*D),1/(rate 2-rate d)+2+u,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,logScale_grows.eventually (eventually_ge_atTop 1),
    logScale_grows.eventually (eventually_gt_atTop (-2*log l)),
    logScale_grows.eventually (eventually_ge_atTop (4*D))] with ε he hL hL' hL''
  refine ⟨zero_lt_one.trans_le hL,?_,log_upper hd₂ hδ he hL hu hc⟩
  have hN := log_lower hd₂ hp he hl (by linarith) hb
  have hv := Nat.cast_le (α := ℝ) |>.mpr hN
  have ht := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (logScale ε/(2*D)))
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hv hp.le]

end

end Collatz.Oscillation
