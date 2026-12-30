module

public import Energy.Increment.Adjoint

@[expose] public section

/-! The adjoint step has a third-order term even after matching
the variance. Its coefficient is independent of the initial rows. -/

namespace Energy.Increment
open Gaussian Real
noncomputable section

def h₂ (x : ℝ) := -(2*hermite x + x*h₁ x)
def h₃ (x : ℝ) := -(3*h₁ x + x*h₂ x)
def h₄ (x : ℝ) := -(4*h₂ x + x*h₃ x)

lemma h₂_decay : Decay h₂ := by
  simpa only [h₂,neg_one_mul] using! ((hermite_decay.mul 2).add h₁_decay.shift).mul (-1)

lemma h₃_decay : Decay h₃ := by
  simpa only [h₃,neg_one_mul] using! ((h₁_decay.mul 3).add h₂_decay.shift).mul (-1)

lemma h₄_decay : Decay h₄ := by
  simpa only [h₄,neg_one_mul] using! ((h₂_decay.mul 4).add h₃_decay.shift).mul (-1)

lemma h₂_deriv (x : ℝ) : HasDerivAt h₂ (h₃ x) x := by
  apply (((hermite_deriv x).const_mul 2).add
    ((hasDerivAt_id' x).mul (h₁_deriv x))).neg.congr_deriv
  unfold h₃ h₂
  ring

lemma h₃_deriv (x : ℝ) : HasDerivAt h₃ (h₄ x) x := by
  apply (((h₁_deriv x).const_mul 3).add
    ((hasDerivAt_id' x).mul (h₂_deriv x))).neg.congr_deriv
  unfold h₄ h₂
  ring

lemma upper_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d : ℝ,
    |upper (x+d) - (upper x - d*pdf x + d^2/2*hermite x + d^3/6*h₁ x)| ≤ C*|d|^4 := by
  obtain ⟨C,hC,h⟩ := h₂_decay.bound
  have h₁' (x : ℝ) : HasDerivAt h₁ (h₂ x) x := h₁_deriv x
  have hg (x : ℝ) : HasDerivAt (fun z => -pdf z) (hermite x) x := by
    simpa only [Pi.neg_def,neg_neg] using (pdf_deriv x).neg
  refine ⟨C,hC,fun x d => ?_⟩
  simpa only [mul_neg,← sub_eq_add_neg] using
    taylor_four upper_deriv hg hermite_deriv h₁' hC h x d

lemma upper_scale : ∃ C : ℝ, 0 ≤ C ∧ ∀ x u, 0 ≤ u → u ≤ 1/2 →
    |upper (dilation u*x) - (upper x - u/2*hermite x)| ≤ C*u^2 := by
  obtain ⟨C,hC,h⟩ := scale_bias 0 1
  refine ⟨C,hC,fun x u hu hv => ?_⟩
  simpa [bias,b₁,hermite,sub_eq_add_neg] using h x u hu hv

def translate (f : ℝ → ℝ) (t x : ℝ) := (4*f (x-t/2)-f (x-2*t))/3

lemma upper_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, 0 ≤ t → t^2 ≤ 1/2 →
    |translate upper t x - upper (dilation (t^2)*x) - (5/12)*t^3*h₁ x| ≤ C*t^4 := by
  obtain ⟨A,hA,ha⟩ := upper_jet
  obtain ⟨B,hB,hb⟩ := upper_scale
  refine ⟨6*A+B,by positivity,fun t x ht hu => ?_⟩
  have h₁' := ha x (-(t/2))
  have h₂' := ha x (-(2*t))
  have h₃' := hb x (t^2) (sq_nonneg _) hu
  simp only [abs_neg,abs_of_nonneg (show 0 ≤ t/2 by positivity),
    abs_of_nonneg (show 0 ≤ 2*t by positivity),← sub_eq_add_neg] at h₁' h₂'
  rw [abs_le] at h₁' h₂' h₃' ⊢
  unfold translate
  constructor <;> linarith [show 0 ≤ A*t^4 by positivity]

lemma poly_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, 0 ≤ t →
    |translate h₁ t x - (h₁ x - t^2/2*h₃ x)| ≤ C*t^3 := by
  obtain ⟨A,hA,ha⟩ := h₄_decay.bound
  have h₁' (x : ℝ) : HasDerivAt h₁ (h₂ x) x := h₁_deriv x
  have hh := taylor_three h₁' h₂_deriv h₃_deriv hA ha
  refine ⟨3*A,by positivity,fun t x ht => ?_⟩
  have h1 := hh x (-(t/2))
  have h2 := hh x (-(2*t))
  simp only [abs_neg,abs_of_nonneg (show 0 ≤ t/2 by positivity),
    abs_of_nonneg (show 0 ≤ 2*t by positivity),← sub_eq_add_neg] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  unfold translate
  constructor <;> linarith [show 0 ≤ A*t^3 by positivity]

lemma poly_scale : ∃ C : ℝ, 0 ≤ C ∧ ∀ x u, 0 ≤ u → u ≤ 1/2 →
    |dilation u^3*h₁ (dilation u*x) - (h₁ x - u/2*h₃ x)| ≤ C*u^2 := by
  obtain ⟨A,hA,ha⟩ := h₃_decay.bound
  obtain ⟨B,hB,hb⟩ := h₄_decay.shift.bound
  let C := 4*A+2*B
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+2*A,by positivity,fun x u hu hv => ?_⟩
  let F (w : ℝ) := w^3*h₁ (w*x)
  let G (w : ℝ) := -(w^2*h₃ (w*x))
  let H (w : ℝ) := -(2*w*h₃ (w*x) + w*(w*x*h₄ (w*x)))
  have hf (w : ℝ) : HasDerivAt F (G w) w := by
    apply (((hasDerivAt_id' w).pow 3).mul
      ((h₁_deriv (w*x)).comp w ((hasDerivAt_id' w).mul_const x))).congr_deriv
    simp only [G,h₃,h₂,Pi.pow_apply,Function.comp_apply]
    ring
  have hg (w : ℝ) : HasDerivAt G (H w) w := by
    apply (((hasDerivAt_id' w).pow 2).mul
      ((h₃_deriv (w*x)).comp w ((hasDerivAt_id' w).mul_const x))).neg.congr_deriv
    simp only [H,Pi.pow_apply,Function.comp_apply]
    ring
  obtain ⟨h₁',h₂',h₃'⟩ := dilation_bounds hu hv
  let v := dilation u
  have hv' : v - 1 ≤ u := h₂'
  have hh (w : ℝ) (hw : w ∈ Set.Icc 1 v) : |H w| ≤ C := by
    have h : |w| ≤ 2 := by rw [abs_of_pos (by linarith [hw.1] : 0 < w)];linarith [hw.2]
    unfold H C
    rw [abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    exact add_le_add (mul_le_mul (by linarith) (ha _) (abs_nonneg _) (by norm_num))
      (mul_le_mul h (hb _) (abs_nonneg _) (by norm_num))
  let J (w : ℝ) := F w + (v-w)*G w
  have hj (w : ℝ) (_ : w ∈ Set.Icc 1 v) : HasDerivAt J (H w*(v-w)) w := by
    apply ((hf w).add (((hasDerivAt_id' w).const_sub v).mul (hg w))).congr_deriv
    ring
  have hu' : |J v - J 1| ≤ C*u*(v-1) := by
    apply segment_bound h₁' hj
    intro w hw
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact mul_le_mul (hh w hw) (by linarith [hw.1]) (sub_nonneg.mpr hw.2) hC
  simp only [J,F,G,sub_self,zero_mul,add_zero,one_pow,one_mul] at hu'
  have hs := mul_le_mul h₃' (ha x) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hs
  change |(v-1-u/2)*h₃ x| ≤ _ at hs
  change |v^3*h₁ (v*x) - _| ≤ _
  rw [abs_le] at hs hu' ⊢
  constructor <;> linarith only [hs,hu',mul_le_mul_of_nonneg_left hv' (mul_nonneg hC hu)]

lemma poly_change : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, 0 ≤ t → t^2 ≤ 1/2 →
    |translate h₁ t x - dilation (t^2)^3*h₁ (dilation (t^2)*x)| ≤ C*t^3 ∧
    |translate h₁ t x - h₁ x| ≤ C*t := by
  obtain ⟨A,hA,ha⟩ := poly_step
  obtain ⟨B,hB,hb⟩ := poly_scale
  obtain ⟨D,hD,hd⟩ := h₃_decay.bound
  refine ⟨A+B+D,by positivity,fun t x ht hu => ?_⟩
  have h1 := ha t x ht
  have h2 := hb x (t^2) (sq_nonneg t) hu
  have h3 := mul_le_mul_of_nonneg_left (hd x) (sq_nonneg t)
  rw [show t^2 * |h₃ x| = |t^2 * h₃ x| by rw [abs_mul,abs_of_nonneg (sq_nonneg t)]] at h3
  have hu' : t ≤ 1 := by nlinarith
  have hl (a : ℝ) (p : ℕ) (h : 0 ≤ a) :=
    mul_le_mul_of_nonneg_left hu' (show 0 ≤ a * t^p by positivity)
  rw [abs_le] at h1 h2 h3
  constructor <;> rw [abs_le] <;> constructor
  all_goals linarith only [h1,h2,h3,hl B 3 hB,hl A 2 hA,hl A 1 hA,hl D 1 hD,
    show 0 ≤ D*t^3 by positivity,show 0 ≤ D*t by positivity,show 0 ≤ B*t by positivity]

def smooth (u t w z : ℝ) := upper (t*(w+z)) - (5/12)*u*t^3*h₁ (t*(w+z))

lemma smooth_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ u t w z : ℝ,
    0 ≤ u → 0 ≤ t → t^2 ≤ 1/2 → u*t^2 ≤ 1 →
    |step (smooth (u+1) t w) z - smooth u (dilation (t^2)*t) w z| ≤ C*t^4 := by
  obtain ⟨A,hA,ha⟩ := upper_step
  obtain ⟨B,hB,hb⟩ := poly_change
  refine ⟨A+B,by positivity,fun u t w z hu ht ht' hu' => ?_⟩
  let x := t*(w+z)
  let s := dilation (t^2)
  have e : step (smooth (u+1) t w) z - smooth u (dilation (t^2)*t) w z =
    (translate upper t x - upper (s*x) - (5/12)*t^3*h₁ x)
    - (5/12)*t^3*(translate h₁ t x - h₁ x)
    - (5/12)*u*t^3*(translate h₁ t x - s^3*h₁ (s*x)) := by
    unfold step smooth translate x s
    rw [show t*(w+(z-1/2)) = t*(w+z)-t/2 by ring,
      show t*(w+(z-2)) = t*(w+z)-2*t by ring,mul_assoc (dilation (t^2)) t (w+z)]
    ring
  have h1 := ha t x ht ht'
  obtain ⟨h2,h3⟩ := hb t x ht ht'
  rw [e]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 5/12*t^3),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 5/12*u*t^3)]
  apply (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by positivity)))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ B*t^4 by positivity),
    show 0 ≤ B*t^4 by positivity]

end
end Energy.Increment
