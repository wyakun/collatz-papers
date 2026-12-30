module

public import Energy.Edge.Operator
public import Energy.Tail.Limits

@[expose] public section

/-! Profile limits at the two boundaries of a half-strip. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

lemma psi_top : Tendsto psi atTop (𝓝 0) := by
  have hu : Tendsto pdf atTop (𝓝 0) := by
    simpa only [zero_div] using! bell_vanishes.div_const mass
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall psi_nn) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [psi_eq]
  exact sub_le_self _ (mul_nonneg ht (upper_nn _))

lemma upper_top : Tendsto upper atTop (𝓝 0) := by
  have h : Tendsto (fun t => area (-t)) atTop (𝓝 0) := by
    simp only [area,neg_neg]
    exact MeasureTheory.tendsto_integral_Ioi_zero tendsto_id
  simpa only [zero_div] using! h.div_const mass

lemma hermite_top : Tendsto hermite atTop (𝓝 0) := by
  have he := weighted_vanishes.div_const mass
  rw [zero_div] at he
  exact he.congr (fun t => by rw [hermite,pdf,mul_div_assoc])

lemma bias_top (A B : ℝ) : Tendsto (bias A B) atTop (𝓝 0) := by
  simpa only [mul_zero,sub_zero] using! (upper_top.const_mul B).sub
    (hermite_top.const_mul (5*A/12))

lemma bias_bottom (A B : ℝ) : Tendsto (fun z => bias A B (-z)) atTop (𝓝 B) := by
  have h := ((upper_top.const_sub 1).const_mul B).add (hermite_top.const_mul (5*A/12))
  rw [sub_zero,mul_one,mul_zero,add_zero] at h
  apply h.congr
  intro z
  rw [bias, show upper (-z) = 1-upper z by linarith [upper_symm z]]
  rw [hermite,hermite,pdf,pdf,bell_neg]
  ring

lemma coord_top {n : ℕ} (hn : 0 < n) : Tendsto (coord n) atTop atTop := by
  rw [show coord n = fun x => (x-drift*n)/width n by funext; apply coord_eq]
  exact (tendsto_atTop_add_const_right _ (-(drift*n)) (tendsto_id (α := ℝ))).atTop_div_const (width_pos hn)

lemma profile_top (B : ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (profile B n) atTop (𝓝 0) := by
  have h := ((psi_top.comp (coord_top hn)).const_mul (amplitude*√(n:ℝ))).add
    ((bias_top amplitude B).comp (coord_top hn))
  rw [mul_zero,add_zero] at h
  exact h

lemma coord_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≤ drift*n/2) :
    drift / (2*sigma)*√(n:ℝ) ≤ -coord n x := by
  have hs := sigma_pos
  rw [coord_eq,← neg_div,le_div_iff₀ (width_pos hn),width]
  have he : drift / (2*sigma)*√(n:ℝ)*(sigma*√(n:ℝ)) = drift*n/2 := by
    rw [mul_mul_mul_comm,← pow_two,sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  linarith

lemma profile_split {n : ℕ} (hn : 0 < n) (B x : ℝ) :
    profile B n x - (slope*n-alpha*x+B) =
      amplitude*√(n:ℝ)*psi (-coord n x) + (bias amplitude B (coord n x)-B) := by
  have hs := sigma_pos
  have he : amplitude*√(n:ℝ)*coord n x = alpha*x - slope*n := by
    rw [amplitude,coord_eq,width,← alpha_drift]
    field_simp
  rw [profile,psi_reflect]; linarith

theorem profile_bottom (B X : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ≤ X,
      |profile B n x - (slope*n-alpha*x+B)| ≤ ε := by
  let c := drift / (2*sigma)
  have hc : 0 < c := div_pos drift_pos (by have := sigma_pos; positivity)
  have ht := (hermite_top.const_mul (|amplitude|/c)).add ((bias_bottom amplitude B).sub_const B).abs
  rw [sub_self,abs_zero,mul_zero,add_zero] at ht
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually_lt_const he)
  have hl := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  have hu : Tendsto (fun n : ℕ => drift*n/2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop drift_pos).atTop_div_const (by norm_num)
  filter_upwards [hl.eventually (eventually_ge_atTop R),hu.eventually (eventually_ge_atTop X),
    eventually_gt_atTop 0] with n h1 h2 hn x hx
  have hz : c*√(n:ℝ) ≤ -coord n x := coord_le hn (hx.trans h2)
  have hp : 0 ≤ -coord n x := (mul_nonneg hc.le (sqrt_nonneg _)).trans hz
  have hb := hR (-coord n x) (le_trans h1 hz)
  rw [neg_neg] at hb
  rw [profile_split hn]
  refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans hb.le)
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (psi_nn _),psi_eq]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg hp (upper_nn _))) (by positivity))
  rw [hermite,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pdf_pos _).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_left hz (abs_nonneg amplitude)]

end
end Energy.Edge

/-! Matching the boundary values of the profile to the finite parts
of the row energy and the clipped Haar moment. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

def base : ℝ := intercept - finitePart
def remainder (n : ℕ) (x : ℝ) := excess n x - profile base n x

lemma window_uniform (hm : Mixing) (X : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ≤ X, |fixed x - window n x| ≤ ε := by
  have h := (Rapid.absoluteTail hm).tends.const_mul (2*exp X)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const he] with n hn x hx
  exact (fixed_bound hm n x).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by norm_num : (0:ℝ) ≤ 2))
    (tail_nonneg _ _)).trans hn.le)

theorem remainder_left (hm : Mixing) (X : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ≤ X,
      |remainder n x - (finitePart - Height.residual x)| ≤ ε := by
  have hp := pairMoment_of_mixing hm
  have hu := (energy_rapid hm hp).tends.abs
  rw [abs_zero] at hu
  have ht : 0 < ε/3 := by positivity
  filter_upwards [hu.eventually_lt_const ht,window_uniform hm X ht,
    profile_bottom base X ht] with n h1 h2 h3 x hx
  have hh := abs_lt.mp h1
  have hd := abs_le.mp (h2 x hx)
  have hf := abs_le.mp (h3 x hx)
  rw [remainder,excess,Height.residual,abs_le]
  unfold base at hf ⊢
  constructor <;> linarith

theorem remainder_right {n : ℕ} (hn : 0 < n) :
    Tendsto (remainder n) atTop (𝓝 0) := by
  have h : Tendsto (excess n) atTop (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop ((n:ℝ)*log 3)] with x hx
    rw [excess,window_end hx,sub_self]
  have hu := h.sub (profile_top base hn)
  rw [sub_zero] at hu
  exact hu

lemma remainder_ct (n : ℕ) : Continuous (remainder n) := by
  have hw : Continuous (window n) := by
    unfold window cappedMean rowMean capped
    fun_prop
  have hx : Continuous (coord n) := by unfold coord loc; fun_prop
  have hu : Continuous (psi ∘ coord n) :=
    (continuous_iff_continuousAt.mpr (fun t => (psi_deriv t).continuousAt)).comp hx
  have hb : Continuous (bias amplitude base ∘ coord n) :=
    (continuous_iff_continuousAt.mpr (fun t => (bias_deriv _ _ t).continuousAt)).comp hx
  exact (continuous_const.sub hw).sub ((continuous_const.mul hu).add hb)

end
end Energy.Edge

/-! Matching the constant transport coefficient at a fixed but arbitrarily
large threshold. Both error terms fit a common comparison principle. -/

namespace Energy.Edge
open Real Height Filter Topology
noncomputable section

def major (u P C : ℝ) (n : ℕ) (x : ℝ) :=
  |remainder n x| + P*wall u x + C*unit n

lemma major_law (hp : PairMoment) :
    ∃ u : ℝ, 0 < u ∧ ∃ P C : ℝ, 0 ≤ P ∧ 0 ≤ C ∧
      ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 ≤ x → op (major u P C) n x ≤ 0 := by
  obtain ⟨u,hu,D,hD,hd⟩ := charge_decay hp
  obtain ⟨C,hC,hc⟩ := profile_defect base
  have hμ := drift_pos
  let P := D/(3*drift*u)
  have hP : 0 ≤ P := by unfold P; positivity
  have hP' : P * (3*drift*u) = D := div_mul_cancel₀ _ (by positivity)
  refine ⟨u,hu,P,C,hP,hC,fun n hn x hx => ?_⟩
  have he : op remainder n x = charge n x - op (profile base) n x := by
    unfold op remainder
    linarith [excess_balance n x]
  have hi := (abs_op remainder n x).trans_eq (congrArg abs he)
  have hb := hi.trans (abs_sub _ _)
  rw [abs_of_nonneg (charge_nn _ _)] at hb
  have h1 := hb.trans (add_le_add (hd n x hx) (hc n hn x))
  have h2 := mul_le_mul_of_nonneg_left (wall_balance u x) hP
  rw [← mul_assoc P (3*drift*u),hP'] at h2
  change _ ≤ D*wall u x + _ at h1
  have h3 := mul_le_mul_of_nonneg_left (unit_drop hn) hC
  unfold op at h1 ⊢
  unfold major
  linarith only [h1,h2,h3]

lemma major_ct (u P C : ℝ) (n : ℕ) : Continuous (major u P C n) := by
  unfold major wall
  have := remainder_ct n
  fun_prop

lemma major_boundary (hm : Mixing) {u : ℝ} (hu : 0 < u) (P C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ᶠ n : ℕ in atTop,
      (∀ x, X-b ≤ x → x ≤ X → major u P C n x ≤ ε) ∧
      (∀ᶠ x in atTop, major u P C n x ≤ ε) := by
  have hq : 0 < ε/4 := by positivity
  have h1 := (constant_limit hm (pairMoment_of_mixing hm)).const_sub finitePart
  rw [sub_self] at h1
  have hw : Tendsto (fun x => P*wall u x) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hu)).const_mul P
    rw [mul_zero] at h
    exact h
  have hs := h1.abs
  rw [abs_zero] at hs
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    ((hs.eventually_lt_const hq).and (hw.eventually_lt_const hq)))
  refine ⟨X+b,add_nonneg (hX X le_rfl).1 b_pos.le,?_⟩
  have ht := unit_vanishes.const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const hq,
    remainder_left hm (X+b) hq] with n hn hv hr
  constructor
  · intro x hx hx'
    obtain ⟨_,hb,hc⟩ := hX x (by linarith)
    have hi := abs_le.mp (hr x hx')
    obtain ⟨h2,h3⟩ := abs_lt.mp hb
    rw [major]
    rcases le_total 0 (remainder n x) with h|h
    · rw [abs_of_nonneg h]; linarith
    rw [abs_of_nonpos h]; linarith
  have hl := (remainder_right hn).abs.add hw
  rw [abs_zero,add_zero] at hl
  filter_upwards [hl.eventually_lt_const hq] with t hh
  rw [major]; linarith

theorem excess_profile (hm : Mixing) : Vanishes (fun n x => excess n x-profile base n x) := by
  obtain ⟨u,hu,P,C,hP,hC,h⟩ := major_law (pairMoment_of_mixing hm)
  apply wash_out (f := remainder) _ (major_ct u P C) h
  · exact fun ε he => major_boundary hm hu P C he
  intro n x
  unfold major
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hP (wall_nn _ _)))
    (le_add_of_nonneg_right (mul_nonneg hC (by unfold unit; positivity)))

end
end Energy.Edge

/-! Fixed additive shifts of a moving logarithmic threshold.
Uniformity in the threshold avoids differentiating an error term. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

lemma coord_move (n : ℕ) (x h : ℝ) :
    coord n (x+h) = coord n x + (h/sigma)*unit n := by
  rw [coord,coord,loc,loc,unit]
  ring

lemma profile_difference (B h : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ x : ℝ,
    |profile B n x - profile B n (x+h) - alpha*h*upper (coord n x)| ≤ C*unit n := by
  obtain ⟨P,hP,hp⟩ := pdf_decay.bound
  obtain ⟨K,hK,hk⟩ := (b₁_decay amplitude B).bound
  let q := h/sigma
  refine ⟨|amplitude| * P*q^2 + K * |q|,by positivity,fun n hn x => ?_⟩
  let y := coord n x
  let d := q * unit n
  have hs := sigma_pos
  have hn' := unit_pos hn
  have hej : amplitude*√(n:ℝ)*d = alpha*h := by
    unfold amplitude d q unit
    field_simp
  have hd (t : ℝ) : HasDerivAt (fun z => -upper z) (pdf t) t := by
    simpa only [Pi.neg_def,neg_neg] using (upper_deriv t).neg
  have hh := taylor_two psi_deriv hd hP hp y d
  have hu := Gaussian.local_bound (y+d) y (bias_deriv amplitude B) (fun z _ => hk z)
  rw [add_sub_cancel_left] at hu
  have he : profile B n x - profile B n (x+h) - alpha*h*upper (coord n x) =
      -(amplitude*√(n:ℝ)*(psi (y+d) - (psi y + d*(-upper y)))) -
        (bias amplitude B (y+d) - bias amplitude B y) := by
    rw [profile,profile,coord_move,← hej]
    change amplitude*√(n:ℝ)*psi y + bias amplitude B y -
      (amplitude*√(n:ℝ)*psi (y+d)+bias amplitude B (y+d)) - _ * upper y = _
    ring
  rw [he,add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_neg,abs_mul]
    apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),sq_abs]
    unfold d unit
    field_simp
  apply hu.trans_eq
  unfold d
  rw [abs_mul,abs_of_pos hn',mul_assoc]

lemma cap_difference (hm : Mixing) (h : ℝ) :
    Vanishes (fun n x => window n (x+h) - window n x - alpha*h*upper (coord n x)) := by
  intro ε he
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨C,_,hc⟩ := profile_difference base h
  obtain ⟨X,hX⟩ := excess_profile hm (ε/3) h3
  have hu := unit_vanishes.const_mul C
  rw [mul_zero] at hu
  refine ⟨max X (X-h),?_⟩
  filter_upwards [hX,hu.eventually_lt_const h3,eventually_gt_atTop 0] with n hn hb hn' x hx
  have h1 := abs_le.mp (hn x ((le_max_left _ _).trans hx))
  have h2 := abs_le.mp (hn (x+h) (by linarith [(le_max_right X (X-h))]))
  have h4 := abs_le.mp (hc n hn' x)
  unfold excess at h1 h2
  rw [abs_le]
  constructor <;> linarith

end
end Energy.Edge

/-! A moving version of the critical tail, and the expansion for
the square-biased law above a strict threshold. -/

namespace Energy.Edge
open Real Height Gaussian Filter Topology
noncomputable section

def strict (n : ℕ) (x : ℝ) := (exp x)^2 * exceed n (exp x)

def edgeConstant := base + kappa

lemma scaled_squeeze {a b c ε p s u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (h1 : a*(kappa-ε/2) < c) (h2 : c < b*(kappa+ε/2))
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : b*s ≤ u) (hr : v ≤ a*s)
    (hu : |u-c*p| ≤ min a b * (ε/2)) (hv : |v-c*p| ≤ min a b * (ε/2)) :
    |s-kappa*p| ≤ ε := by
  have hu' := (abs_le.mp hu).2.trans
    (mul_le_mul_of_nonneg_right (min_le_right a b) (half_pos he).le)
  have hv' := (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left a b)
    (half_pos he).le)).trans (abs_le.mp hv).1
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_right h1.le hp,
      mul_le_mul_of_nonneg_left hp' (mul_nonneg ha.le he.le)]
  apply le_of_mul_le_mul_left _ hb
  linarith [mul_le_mul_of_nonneg_right h2.le hp,
    mul_le_mul_of_nonneg_left hp' (mul_nonneg hb.le he.le)]

theorem moving_tail (hm : Mixing) :
    Vanishes (fun n x => strict n x - kappa*upper (coord n x)) := by
  intro ε he
  obtain ⟨h,hp,h1,h2⟩ := squeeze_width (half_pos he)
  have ha : 0 < exp (2*h)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hb : 0 < 1-exp (-(2*h)) := sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity)))
  have ht := mul_pos (lt_min ha hb) (half_pos he)
  obtain ⟨X,hX⟩ := cap_difference hm h _ ht
  obtain ⟨Y,hY⟩ := cap_difference hm (-h) _ ht
  refine ⟨max X Y,?_⟩
  filter_upwards [hX,hY] with n hn hy x hx
  obtain ⟨hu,hv⟩ := window_squeeze n x hp
  apply scaled_squeeze ha hb he h1 h2 (upper_nn _) (upper_le _) hu hv _
    (hn _ ((le_max_left _ _).trans hx))
  have hs := hy x ((le_max_right _ _).trans hx)
  rw [← abs_neg] at hs
  convert hs using 2
  ring_nf

lemma profile_sub (n : ℕ) (x : ℝ) :
    profile edgeConstant n x = profile base n x + kappa*upper (coord n x) := by
  rw [profile,profile,bias,bias,edgeConstant]
  ring

theorem strict_profile (hm : Mixing) :
    Vanishes (fun n x => above n x - profile edgeConstant n x) := by
  intro ε he
  obtain ⟨X,hX⟩ := excess_profile hm (ε/2) (half_pos he)
  obtain ⟨Y,hY⟩ := moving_tail hm (ε/2) (half_pos he)
  refine ⟨max X Y,?_⟩
  filter_upwards [hX,hY] with n hn hy x hx
  have h1 := abs_le.mp (hn x ((le_max_left _ _).trans hx))
  have h2 := abs_le.mp (hy x ((le_max_right _ _).trans hx))
  unfold strict at h2
  rw [above_eq,profile_sub,abs_le]
  constructor <;> linarith

end
end Energy.Edge
