module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Energy.Gaussian.Functions

@[expose] public section

/-! Uniform Taylor estimates from the real mean value theorem.
Differentiate the Taylor polynomial in its base point, with the other
endpoint held fixed. -/

namespace Energy.Gaussian
open Set
noncomputable section

variable {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {C : ℝ}

lemma segment_bound {x y : ℝ} (h : x ≤ y)
    (hd : ∀ z ∈ Icc x y, HasDerivAt f (f₁ z) z)
    (hb : ∀ z ∈ Icc x y, |f₁ z| ≤ C) :
    |f y - f x| ≤ C * (y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f f₁ h
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (hb c (Ioo_subset_Icc_self hc)) (sub_nonneg.mpr h.le)

lemma local_bound (x y : ℝ) (hd : ∀ z, HasDerivAt f (f₁ z) z)
    (hb : ∀ z, |x-z| ≤ |x-y| → |f₁ z| ≤ C) :
    |f x - f y| ≤ C * |x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply segment_bound h (fun z _ => hd z)
    intro z hz
    apply hb
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hz.1]
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
  apply segment_bound h (fun z _ => hd z)
  intro z hz
  apply hb
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hz.1),
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [hz.2]

lemma taylor_two (h : ∀ x, HasDerivAt f (f₁ x) x) (h1 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hC : 0 ≤ C) (hb : ∀ x, |f₂ x| ≤ C) (x d : ℝ) :
    |f (x+d) - (f x + d*f₁ x)| ≤ C * |d| ^ 2 := by
  let F (z : ℝ) := f z + (x+d-z)*f₁ z
  have hd (z : ℝ) : HasDerivAt F (f₂ z*(x+d-z)) z := by
    have he := (h z).add (((hasDerivAt_id' z).const_sub (x+d)).mul (h1 z))
    apply he.congr_deriv
    ring
  have hu := local_bound (C := C * |d|) (x+d) x hd (fun z hz =>
    (abs_mul _ _).trans_le (mul_le_mul (hb z) (by simpa using hz) (abs_nonneg _) hC))
  simpa only [F,sub_self,zero_mul,add_zero,add_sub_cancel_left,pow_two,mul_assoc] using hu

lemma taylor_three_on (h : ∀ x, HasDerivAt f (f₁ x) x) (h1 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h2 : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hC : 0 ≤ C) (x d : ℝ) (hb : ∀ z, |x+d-z| ≤ |d| → |f₃ z| ≤ C) :
    |f (x+d) - (f x + d*f₁ x + d^2/2*f₂ x)| ≤ C * |d| ^ 3 := by
  let F (z : ℝ) := f z + (x+d-z)*f₁ z + (x+d-z)^2/2*f₂ z
  have hd (z : ℝ) : HasDerivAt F (f₃ z*(x+d-z)^2/2) z := by
    have ha := (hasDerivAt_id' z).const_sub (x+d)
    have he := ((h z).add (ha.mul (h1 z))).add (((ha.pow 2).div_const 2).mul (h2 z))
    apply he.congr_deriv
    simp only [Pi.pow_apply]
    ring
  have hu := local_bound (C := C * |d|^2) (x+d) x hd (by
    intro z hz
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_pow]
    have hle := mul_le_mul (hb z (by simpa only [add_sub_cancel_left] using hz))
      (pow_le_pow_left₀ (abs_nonneg _) hz 2)
      (sq_nonneg _) hC
    rw [add_sub_cancel_left] at hle
    linarith [show 0 ≤ |f₃ z| * |x+d-z|^2 by positivity])
  simpa only [F,sub_self,zero_mul,add_zero,mul_zero,
    zero_div,add_sub_cancel_left,pow_succ,mul_assoc] using hu

lemma taylor_four_on (h : ∀ x, HasDerivAt f (f₁ x) x) (h1 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h2 : ∀ x, HasDerivAt f₂ (f₃ x) x) (h3 : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hC : 0 ≤ C) (x d : ℝ) (hb : ∀ z, |x+d-z| ≤ |d| → |f₄ z| ≤ C) :
    |f (x+d) - (f x + d*f₁ x + d^2/2*f₂ x + d^3/6*f₃ x)| ≤ C * |d| ^ 4 := by
  let F (z : ℝ) := f z + (x+d-z)*f₁ z + (x+d-z)^2/2*f₂ z + (x+d-z)^3/6*f₃ z
  have hd (z : ℝ) : HasDerivAt F (f₄ z*(x+d-z)^3/6) z := by
    have ha := (hasDerivAt_id' z).const_sub (x+d)
    have he := (((h z).add (ha.mul (h1 z))).add
      (((ha.pow 2).div_const 2).mul (h2 z))).add (((ha.pow 3).div_const 6).mul (h3 z))
    apply he.congr_deriv
    simp only [Pi.pow_apply]
    ring
  have hu := local_bound (C := C * |d|^3) (x+d) x hd (by
    intro z hz
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6),abs_mul,abs_pow]
    have hle := mul_le_mul (hb z (by simpa only [add_sub_cancel_left] using hz))
      (pow_le_pow_left₀ (abs_nonneg _) hz 3)
      (by positivity) hC
    rw [add_sub_cancel_left] at hle
    linarith [show 0 ≤ |f₄ z| * |x+d-z|^3 by positivity])
  simpa only [F,sub_self,zero_mul,add_zero,mul_zero,
    zero_div,add_sub_cancel_left,pow_succ,mul_assoc] using hu

lemma taylor_three (h : ∀ x, HasDerivAt f (f₁ x) x) (h1 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h2 : ∀ x, HasDerivAt f₂ (f₃ x) x)
    (hC : 0 ≤ C) (hb : ∀ x, |f₃ x| ≤ C) (x d : ℝ) :
    |f (x+d) - (f x + d*f₁ x + d^2/2*f₂ x)| ≤ C * |d| ^ 3 :=
  taylor_three_on h h1 h2 hC x d (fun z _ => hb z)

lemma taylor_four (h : ∀ x, HasDerivAt f (f₁ x) x) (h1 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h2 : ∀ x, HasDerivAt f₂ (f₃ x) x) (h3 : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hC : 0 ≤ C) (hb : ∀ x, |f₄ x| ≤ C) (x d : ℝ) :
    |f (x+d) - (f x + d*f₁ x + d^2/2*f₂ x + d^3/6*f₃ x)| ≤ C * |d| ^ 4 :=
  taylor_four_on h h1 h2 h3 hC x d (fun z _ => hb z)

end
end Energy.Gaussian

/-! Changing the variance by a factor 1-u. We use a dilation ≥ 1
so that the Gaussian bounds hold uniformly in the spatial coordinate. -/

namespace Energy.Gaussian
noncomputable section
open Real Set

def dilation (u : ℝ) := (√(1-u))⁻¹

lemma dilation_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    1 ≤ dilation u ∧ dilation u-1 ≤ u ∧ |dilation u-1-u/2| ≤ 2*u^2 := by
  have h : 0 < 1-u := by linarith
  have hs : 1 ≤ dilation u := by
    rw [dilation,one_le_inv₀ (by positivity)]
    exact sqrt_le_one.mpr (by linarith)
  have he : dilation u ^ 2 * (1-u) = 1 := by
    rw [dilation,inv_pow,sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  have h2 : dilation u ^ 2 ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg (dilation u))]
  have h3 : dilation u-1 ≤ u := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hu, sq_nonneg (dilation u-1)]
  refine ⟨hs,h3,?_⟩
  have hi : 2*(dilation u-1-u/2) = u^2*(dilation u)^2-(dilation u-1)^2 := by
    linarith [congrArg (u * ·) he]
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg u),
    pow_le_pow_left₀ (by linarith : 0 ≤ dilation u-1) h3 2,
    mul_nonneg (sq_nonneg u) (sq_nonneg (dilation u))]

lemma dilation_step {f f₁ f₂ : ℝ → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, 1 ≤ t → HasDerivAt f (f₁ t) t)
    (h1 : ∀ t, 1 ≤ t → HasDerivAt f₁ (f₂ t) t)
    (h2 : ∀ t, 1 ≤ t → |f₂ t| ≤ C) (hD : |f₁ 1| ≤ D)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    |f (dilation u) - (f 1 + u/2*f₁ 1)| ≤ (C+2*D)*u^2 := by
  let r := dilation u
  obtain ⟨hs,hb,he⟩ := dilation_bounds hu hu'
  let F (z : ℝ) := f z + (r-z)*f₁ z
  have hd (z : ℝ) (hz : z ∈ Icc 1 r) : HasDerivAt F (f₂ z*(r-z)) z := by
    have hh := (h z hz.1).add (((hasDerivAt_id' z).const_sub r).mul (h1 z hz.1))
    apply hh.congr_deriv
    ring
  have h3 : |F r-F 1| ≤ C*u*(r-1) := by
    apply segment_bound hs hd
    intro z hz
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2)]
    exact mul_le_mul (h2 _ hz.1) (by change r-1 ≤ u at hb; linarith [hz.1])
      (sub_nonneg.mpr hz.2) hC
  simp only [F,sub_self,zero_mul,add_zero] at h3
  have h4 := mul_le_mul he hD (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h4
  change |f r - _| ≤ _
  change r - 1 ≤ u at hb
  change |(r-1-u/2)*f₁ 1| ≤ _ at h4
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hC hu)]

end
end Energy.Gaussian

/-! Taylor estimates in the variance parameter. -/

namespace Energy.Gaussian
noncomputable section

def stretch (x t : ℝ) := psi (t*x)/t
def stretch₁ (x t : ℝ) := -pdf (t*x)/t^2
def stretch₂ (x t : ℝ) := ((t*x)*hermite (t*x)+2*pdf (t*x))/t^3

lemma stretch_deriv (x t : ℝ) (ht : 1 ≤ t) :
    HasDerivAt (stretch x) (stretch₁ x t) t := by
  have ht' := zero_lt_one.trans_le ht
  have h := (psi_deriv (t*x)).comp t ((hasDerivAt_id' t).mul_const x)
  apply (h.div (hasDerivAt_id' t) ht'.ne').congr_deriv
  change ((-upper (t*x) * (1*x)) * t - psi (t*x)*1) / t^2 = _
  rw [stretch₁,psi_eq]
  ring

lemma stretch₁_deriv (x t : ℝ) (ht : 1 ≤ t) :
    HasDerivAt (stretch₁ x) (stretch₂ x t) t := by
  have ht' := zero_lt_one.trans_le ht
  have h := (pdf_deriv (t*x)).comp t ((hasDerivAt_id' t).mul_const x)
  apply (h.neg.div ((hasDerivAt_id' t).pow 2) (by simpa using ht'.ne')).congr_deriv
  simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,stretch₂]
  field_simp
  ring

theorem scale_call : ∃ C : ℝ, 0 ≤ C ∧ ∀ x u, 0 ≤ u → u ≤ 1/2 →
    |stretch x (dilation u) - (psi x - u/2*pdf x)| ≤ C*u^2 := by
  obtain ⟨C,hC,h⟩ := (hermite_decay.shift.add (pdf_decay.mul 2)).bound
  obtain ⟨D,hD,h'⟩ := pdf_decay.bound
  refine ⟨C+2*D,by positivity,fun x u hu hv => ?_⟩
  have hb (t : ℝ) (ht : 1 ≤ t) : |stretch₂ x t| ≤ C := by
    rw [stretch₂,abs_div,abs_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ ht)).trans (h (t*x))
  have he := dilation_step hC (stretch_deriv x) (stretch₁_deriv x) hb
    (show |stretch₁ x 1| ≤ D by simpa [stretch₁] using h' x) hu hv
  simpa only [stretch,stretch₁,one_mul,one_pow,div_one,mul_neg,← sub_eq_add_neg] using he

theorem scale_bias (A B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x u, 0 ≤ u → u ≤ 1/2 →
    |bias A B (dilation u*x) - (bias A B x + u/2*(x*b₁ A B x))| ≤ C*u^2 := by
  obtain ⟨C,hC,h⟩ := (b₂_decay A B).shift.shift.bound
  obtain ⟨D,hD,h'⟩ := (b₁_decay A B).shift.bound
  refine ⟨C+2*D,by positivity,fun x u hu hv => ?_⟩
  let F (t : ℝ) := bias A B (t*x)
  let G (t : ℝ) := x*b₁ A B (t*x)
  let J (t : ℝ) := x*(x*b₂ A B (t*x))
  have hf (t : ℝ) (_ : 1 ≤ t) : HasDerivAt F (G t) t := by
    apply ((bias_deriv A B (t*x)).comp t ((hasDerivAt_id' t).mul_const x)).congr_deriv
    unfold G; ring
  have hg (t : ℝ) (_ : 1 ≤ t) : HasDerivAt G (J t) t := by
    apply (((b₁_deriv A B (t*x)).comp t ((hasDerivAt_id' t).mul_const x)).const_mul x).congr_deriv
    unfold J; ring
  have hh (t : ℝ) (ht : 1 ≤ t) : |J t| ≤ C := by
    have he := h (t*x)
    rw [show t*x*(t*x*b₂ A B (t*x)) = t^2 * J t by unfold J; ring,
      abs_mul,abs_of_nonneg (sq_nonneg _)] at he
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ ht)).trans he
  have he := dilation_step hC hf hg hh
    (show |G 1| ≤ D by simpa [G] using h' x) hu hv
  simpa only [G,F,one_mul] using he

end
end Energy.Gaussian
