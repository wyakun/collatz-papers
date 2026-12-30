module

public import Energy.Edge.Profile

@[expose] public section

/-! Center the signed discrepancy before taking its absolute value.
Only the moving upper edge can carry its maximum to constant order. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

def signed (n : ℕ) (x : ℝ) := above n x - collision n * reference n x
def main (n : ℕ) := amplitude * √(n:ℝ) * psi 0
def change (n : ℕ) (x : ℝ) :=
  bias amplitude edgeConstant (coord n x) - (collision n-slope*n) * reference n x

lemma amplitude_pos (hm : Mixing) : 0 < amplitude :=
  mul_pos (alpha_pos hm (pairMoment_of_mixing hm)) sigma_pos

lemma unsigned (n : ℕ) (x : ℝ) :
    collision n * distance n x = |signed n x| := by
  have h := zero_lt_one.trans_le (collision_one_le n)
  rw [distance,survivor,← abs_of_pos h,← abs_mul,abs_of_pos h,mul_sub,
    mul_div_cancel₀ _ h.ne',signed]

lemma signed_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    signed n x = amplitude * √(n:ℝ)*psi |coord n x| + change n x +
      (above n x - profile edgeConstant n x) := by
  have hu := scaled_ref hn hx
  have he : amplitude * √(n:ℝ) * (psi |coord n x| - psi (coord n x)) =
      -(slope*n*reference n x) := by
    rw [hu]
    rcases le_total (drift*n) x with h|h
    · rw [abs_of_nonneg (by rw [coord_eq]; exact div_nonneg (sub_nonneg.mpr h) (width_pos hn).le),
        max_eq_right (sub_nonpos.mpr h)]
      ring
    have hn0 : coord n x ≤ 0 := by
      rw [coord_eq]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (width_pos hn).le
    rw [abs_of_nonpos hn0,psi_reflect,add_sub_cancel_left,
      max_eq_left (sub_nonneg.mpr h),amplitude,coord_eq,width]
    have hs := sigma_pos
    field_simp
    ring
  unfold signed change profile
  linarith only [he]

lemma small_range (hm : Mixing) (X : ℝ) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ x ≤ X, |signed n x| ≤ C := by
  obtain ⟨B,hB,h⟩ := energy_offset hm (pairMoment_of_mixing hm)
  have ha := alpha_pos hm (pairMoment_of_mixing hm)
  refine ⟨1+B+exp X^2+alpha * |X|,fun n hn x hx => ?_⟩
  rcases le_total x 0 with h0|h0
  · rw [← unsigned]
    exact (below_zero hn h0).trans (by
      linarith [sq_nonneg (exp X),mul_nonneg ha.le (abs_nonneg X)])
  have hp := ref_bounds n x
  have ht := abs_le.mp (h n)
  have ha' := above_le n x
  have hv : collision n-exp X^2 ≤ above n x := by
    rw [above_eq,excess]
    have h1 : 0 ≤ exceed n (exp x) := mean_nonneg _ (fun i => by split <;> simp)
    linarith [(window_le n x).trans (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hx) 2),
      mul_nonneg (sq_nonneg (exp x)) h1]
  have hq : slope*n-alpha*x ≤ slope*n*reference n x := by
    rw [scaled_ref hn h0]
    linarith [mul_le_mul_of_nonneg_left (le_max_left (drift*n-x) (0:ℝ)) ha.le,
      congrArg (fun a : ℝ => a*n) alpha_drift]
  have h2 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hp.2)
  have he := mul_le_mul_of_nonneg_left hp.2 (zero_le_one.trans (collision_one_le n))
  rw [signed,abs_le]
  constructor <;> linarith [sq_nonneg (exp X),mul_nonneg ha.le (abs_nonneg X),
    mul_le_mul_of_nonneg_left (hx.trans (le_abs_self X)) ha.le,
    mul_nonneg hB hp.1]

end
end Energy.Edge

/-! The constant-order term near the leading maximum. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

lemma ref_small {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    reference n x ≤ (sigma/drift)*|coord n x| := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : √(n:ℝ) ≤ (n:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h3 := sigma_pos
  have h4 := drift_pos
  rw [reference,max_eq_left hx,div_le_iff₀ (by positivity)]
  apply max_le _ (by positivity)
  have he : x-drift*n = coord n x * (sigma*√(n:ℝ)) := by
    rw [coord_eq,← width,div_mul_cancel₀ _ (width_pos hn).ne']
  apply le_trans (show drift*n-x ≤ |coord n x * (sigma*√(n:ℝ))| by
    rw [← he]; linarith [neg_le_abs (x-drift*n)])
  rw [abs_mul,abs_of_pos (by positivity : 0 < sigma*√(n:ℝ))]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3.le)
    (abs_nonneg _)).trans_eq
  field_simp

theorem change_bound (hm : Mixing) : ∃ K : ℝ, ∀ n x, |change n x| ≤ K := by
  obtain ⟨B,_,h⟩ := energy_offset hm (pairMoment_of_mixing hm)
  obtain ⟨L,_,hl⟩ := bias_bound amplitude edgeConstant
  refine ⟨L+B,fun n x => (abs_sub _ _).trans (add_le_add (hl _) ?_)⟩
  obtain ⟨ha,hb⟩ := ref_bounds n x
  rw [abs_mul,abs_of_nonneg ha]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (h n)

lemma bias_zero : bias amplitude edgeConstant 0 = edgeConstant/2 := by
  rw [bias,upper_zero,hermite,zero_mul]
  ring

theorem change_near (hm : Mixing) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 ≤ x → |coord n x| < δ →
      |change n x - edgeConstant/2| ≤ ε := by
  obtain ⟨B,hB,h⟩ := energy_offset hm (pairMoment_of_mixing hm)
  let K := (B+1)*(sigma/drift)
  have hσ := sigma_pos
  have hd := drift_pos
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp
    (bias_deriv amplitude edgeConstant 0).continuousAt (ε/2) (half_pos he)
  refine ⟨min r (ε/2/K),lt_min hr (by positivity),fun n hn x hx hy => ?_⟩
  have hu := hc (show dist (coord n x) 0 < r by
    rw [Real.dist_eq,sub_zero]; exact hy.trans_le (min_le_left _ _))
  rw [Real.dist_eq,bias_zero] at hu
  have hv := (lt_div_iff₀ hk).mp (hy.trans_le (min_le_right _ _))
  have ht : |(collision n - slope*n)*reference n x| ≤ ε/2 := by
    rw [abs_mul,abs_of_nonneg (ref_bounds n x).1]
    apply (mul_le_mul ((h n).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)))
      (ref_small hn hx) (ref_bounds n x).1 (by positivity)).trans
    unfold K at hv
    linarith
  rw [change,abs_le]
  constructor <;> linarith [abs_lt.mp hu,abs_le.mp ht]

end
end Energy.Edge

/-! All near-maximizing thresholds have standardized distance tending
to zero. The value at the edge supplies the matching lower bound. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

lemma pdf_zero : pdf 0 = psi 0 := by rw [psi_eq,zero_mul,sub_zero]

lemma limit_top (hm : Mixing) : Tendsto main atTop atTop := by
  have hp := pdf_pos 0
  rw [pdf_zero] at hp
  exact ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (amplitude_pos hm)).atTop_mul_const hp

lemma psi_bound {δ : ℝ} (hd : 0 ≤ δ) {y : ℝ} (h : δ ≤ |y|) : psi |y| ≤ pdf δ := by
  rw [psi_eq]
  apply le_trans (sub_le_self _ (mul_nonneg (abs_nonneg _) (upper_nn _)))
  apply div_le_div_of_nonneg_right _ mass_pos.le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hd h 2) (by norm_num))

theorem away (hm : Mixing) {δ : ℝ} (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, δ ≤ |y| →
      amplitude * √(n:ℝ) * psi |y| + K ≤ main n := by
  have hp : 0 < psi 0 - pdf δ := by
    rw [← pdf_zero,pdf,pdf,sub_pos]
    apply (div_lt_div_iff_of_pos_right mass_pos).mpr
    rw [bell,bell,exp_lt_exp]
    nlinarith
  have ht := ((tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (amplitude_pos hm)).atTop_mul_const hp
  filter_upwards [ht.eventually (eventually_ge_atTop K)] with n hn y hy
  have hh := mul_le_mul_of_nonneg_left (psi_bound hd.le hy)
    (mul_nonneg (amplitude_pos hm).le (sqrt_nonneg (n:ℝ)))
  unfold main
  simp only [Function.comp_apply] at hn
  linarith

lemma large_signed (hm : Mixing) {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ≥ X, |signed n x| ≤ main n + edgeConstant/2 + ε := by
  obtain ⟨K,hK⟩ := change_bound hm
  obtain ⟨δ,hd,hδ⟩ := change_near hm (half_pos he)
  obtain ⟨X,hX⟩ := strict_profile hm (ε/2) (half_pos he)
  refine ⟨max 0 X,?_⟩
  filter_upwards [hX,eventually_gt_atTop 0,away hm hd (K-edgeConstant/2),
    (limit_top hm).eventually (eventually_ge_atTop (K-edgeConstant/2))] with n hx hn hf ht x hx'
  have hx0 := (le_max_left _ _).trans hx'
  have hu := abs_le.mp (hx x ((le_max_right _ _).trans hx'))
  have hv := abs_le.mp (hK n x)
  have hp := mul_nonneg (amplitude_pos hm).le (sqrt_nonneg (n:ℝ))
  rw [signed_eq hn hx0,abs_le]
  constructor
  · linarith [mul_nonneg hp (psi_nn |coord n x|)]
  rcases lt_or_ge |coord n x| δ with hy|hy
  · have hs := mul_le_mul_of_nonneg_left (psi_bound (le_refl 0) (abs_nonneg (coord n x))) hp
    rw [pdf_zero] at hs
    unfold main
    linarith [(abs_le.mp (hδ n hn x hx0 hy)).2]
  linarith [hf _ hy]

theorem peak_upper (hm : Mixing) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, collision n * kolmogorov n ≤ main n + edgeConstant/2 + ε := by
  obtain ⟨X,hX⟩ := large_signed hm he
  obtain ⟨C,hC⟩ := small_range hm X
  filter_upwards [hX,eventually_gt_atTop 0,
    (limit_top hm).eventually (eventually_ge_atTop (C-edgeConstant/2))] with n h hn ht
  have hc := zero_lt_one.trans_le (collision_one_le n)
  rw [← le_div_iff₀' hc]
  apply ciSup_le
  intro x
  rw [le_div_iff₀' hc,unsigned]
  rcases le_total x X with hx|hx
  · exact (hC n hn x hx).trans (by linarith)
  exact h x hx

theorem peak_lower (hm : Mixing) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, main n + edgeConstant/2 - ε ≤ collision n * kolmogorov n := by
  obtain ⟨X,hX⟩ := strict_profile hm _ he
  have ht : Tendsto (fun n : ℕ => drift*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop drift_pos
  filter_upwards [hX,ht.eventually (eventually_ge_atTop X)] with n h hn
  have hc := zero_lt_one.trans_le (collision_one_le n)
  have hb : BddAbove (Set.range (distance n)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    exact distance_le _ _
  have hu : distance n (drift*n) ≤ kolmogorov n := le_ciSup hb _
  rw [at_edge,survivor,div_le_iff₀ hc] at hu
  have hh := (abs_le.mp (h (drift*n) hn)).1
  rw [profile,coord_eq,sub_self,zero_div,bias_zero] at hh
  unfold main
  linarith

theorem peak_value (hm : Mixing) :
    Tendsto (fun n => collision n*kolmogorov n - main n) atTop (𝓝 (edgeConstant/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [peak_upper hm (half_pos he),peak_lower hm (half_pos he)] with n h k
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end Energy.Edge

/-! The second term in the Kolmogorov distance. The survival functions
use a strict upper tail and the supremum is over the entire real line. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

def firstConstant := sigma / (drift*√(2*π))

lemma main_eq (n : ℕ) :
    main n = slope * firstConstant * √(n:ℝ) := by
  rw [main,amplitude,alpha,firstConstant,psi_zero,mass]
  ring

theorem sharp_second (hm : Mixing) :
    Tendsto (fun n : ℕ => (n:ℝ)*(kolmogorov n - firstConstant/√(n:ℝ))) atTop
      (𝓝 (edgeConstant/(2*slope))) := by
  have hp := pairMoment_of_mixing hm
  have he : Tendsto (fun n : ℕ => collision n - slope*n) atTop (𝓝 intercept) := by
    have h := (energy_rapid hm hp).tends.add_const intercept
    rw [zero_add] at h
    exact h.congr (fun n => by ring)
  have hf := he.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hr := ((peak_value hm).sub (hf.mul_const firstConstant)).div (energy_limit hm hp)
    (slope_pos hm hp).ne'
  rw [zero_mul,sub_zero,show edgeConstant/2/slope = edgeConstant/(2*slope) by ring] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc := zero_lt_one.trans_le (collision_one_le n)
  simp only [Pi.div_apply,Function.comp_apply,main_eq]
  field_simp
  linarith [congrArg (fun u => slope*firstConstant*u) (sq_sqrt (Nat.cast_nonneg n))]

theorem sharp_first (hm : Mixing) :
    Tendsto (fun n : ℕ => √(n:ℝ)*kolmogorov n) atTop (𝓝 firstConstant) := by
  have h := (sharp_second hm).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hu := h.add_const firstConstant
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp
  rw [sq_sqrt (Nat.cast_nonneg n)]
  ring_nf
  linarith [congrArg (fun u => kolmogorov n * √(n:ℝ) * u) (sq_sqrt (Nat.cast_nonneg n))]

end
end Energy.Edge
