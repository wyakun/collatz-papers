module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Gaussian half-line integrals. The factor √(2π) is left outside. -/

namespace Energy.Gaussian
noncomputable section
open Real Filter Topology MeasureTheory Set

def mass : ℝ := √(2*π)
def bell (x : ℝ) := Real.exp (-(1/2)*x^2)
def area (x : ℝ) := ∫ t in Ioi (-x), bell t

lemma mass_pos : 0 < mass := by unfold mass; positivity
lemma bell_pos (x : ℝ) : 0 < bell x := exp_pos _
lemma bell_neg (x : ℝ) : bell (-x) = bell x := by simp [bell]
lemma bell_ct : Continuous bell := by unfold bell; fun_prop

lemma bell_int : Integrable bell volume := integrable_exp_neg_mul_sq (by norm_num)
lemma weighted_int : Integrable (fun x => x*bell x) volume :=
  integrable_mul_exp_neg_mul_sq (by norm_num)

lemma bell_deriv (x : ℝ) : HasDerivAt bell (-(x*bell x)) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_mul (-(1/2:ℝ))).exp
  convert h using 1
  · rfl
  simp [bell,Pi.pow_apply]
  ring

lemma area_eq (x : ℝ) : area x = mass/2 + ∫ t in (0:ℝ)..x, bell t := by
  have he := intervalIntegral.integral_Ioi_sub_Ioi' (a := -x) (b := 0)
    bell_int.integrableOn bell_int.integrableOn
  have hz : ∫ t in Ioi (0:ℝ), bell t = mass/2 := by
    simpa only [mass,bell,show π / (1/2)=2*π by ring] using integral_gaussian_Ioi (1/2)
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := x) bell
  simp only [bell_neg,neg_zero] at hr
  rw [hz,← hr] at he
  exact sub_eq_iff_eq_add'.mp he

lemma area_sum (x : ℝ) : area x + area (-x) = mass := by
  rw [area_eq,area_eq]
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := x) bell
  simp only [bell_neg,neg_zero] at hr
  rw [hr,intervalIntegral.integral_symm (-x)]
  ring

lemma area_deriv (x : ℝ) : HasDerivAt area (bell x) x := by
  rw [show area = fun t => mass/2 + ∫ u in (0:ℝ)..t, bell u by funext; apply area_eq]
  exact (intervalIntegral.integral_hasDerivAt_right (bell_ct.intervalIntegrable _ _)
    bell_ct.stronglyMeasurable.stronglyMeasurableAtFilter bell_ct.continuousAt).const_add _

lemma area_nn (x : ℝ) : 0 ≤ area x := integral_nonneg (fun t => (bell_pos t).le)

lemma bell_vanishes : Tendsto bell atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    Real.tendsto_exp_neg_atTop_nhds_zero (Eventually.of_forall fun t => (bell_pos t).le)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  apply Real.exp_le_exp.mpr
  nlinarith

lemma weighted_vanishes : Tendsto (fun t => t*bell t) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => t*exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using mul_nonneg ht (bell_pos _).le
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by linarith)
  nlinarith

lemma weighted_tail (y : ℝ) : ∫ t in Ioi y, t*bell t = bell y := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y)
    (f := fun x => -bell x) (f' := fun x => x*bell x)
    (fun x _ => by simpa [Pi.neg_def] using (bell_deriv x).neg)
    weighted_int.integrableOn bell_vanishes.neg
  simpa using h

end
end Energy.Gaussian

/-! The first one-sided Gaussian moment. -/

namespace Energy.Gaussian
noncomputable section
open Real Filter Topology MeasureTheory Set

def m1 (x : ℝ) := bell x + x*area x
lemma m1_int (x : ℝ) : m1 x = ∫ t in Ioi (-x), (t+x)*bell t := by
  have h := weighted_int.integrableOn (s := Ioi (-x))
  have h' := (bell_int.const_mul x).integrableOn (s := Ioi (-x))
  simp_rw [add_mul]
  rw [integral_add h h', integral_const_mul, weighted_tail, bell_neg, m1, area]

lemma m1_nn (x : ℝ) : 0 ≤ m1 x := by
  rw [m1_int]
  exact setIntegral_nonneg measurableSet_Ioi (fun t ht =>
    mul_nonneg (by linarith [show -x < t from ht]) (bell_pos _).le)

lemma m1_deriv (x : ℝ) : HasDerivAt m1 (area x) x := by
  have h := (bell_deriv x).add ((hasDerivAt_id' x).mul (area_deriv x))
  convert h using 1 <;> first | rfl | ring

end
end Energy.Gaussian

/-! Positive-part integral for a standard Gaussian. -/

namespace Energy.Gaussian
noncomputable section
open Real MeasureTheory Set

def psi (y : ℝ) : ℝ := m1 (-y)/mass
theorem psi_int (y : ℝ) : psi y = (∫ t in Ioi y, (t-y)*bell t)/mass := by
  rw [psi,m1_int,neg_neg]
  simp only [sub_eq_add_neg]

lemma psi_nn (y : ℝ) : 0 ≤ psi y := div_nonneg (m1_nn _) mass_pos.le

lemma psi_zero : psi 0 = 1/mass := by simp [psi,m1,bell]

lemma psi_reflect (y : ℝ) : psi (-y) = psi y + y := by
  rw [psi,psi,neg_neg,m1,m1,bell_neg,← sub_eq_iff_eq_add',← sub_div,
    div_eq_iff mass_pos.ne']
  linarith [congrArg (y * ·) (area_sum y)]

end
end Energy.Gaussian

/-! Uniform polynomial bounds for Gaussian derivatives. -/

namespace Energy.Gaussian
open Real Filter Topology
noncomputable section

def pdf (x : ℝ) := bell x / mass
def upper (x : ℝ) := area (-x) / mass
def hermite (x : ℝ) := x * pdf x

def Decay (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x^k*f x| ≤ C

namespace Decay
variable {f g : ℝ → ℝ}

lemma bound (hf : Decay f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  simpa using hf 0

lemma sub (hf : Decay f) (hg : Decay g) : Decay (fun x => f x - g x) := by
  intro k
  obtain ⟨C,hC,h⟩ := hf k
  obtain ⟨D,hD,h'⟩ := hg k
  refine ⟨C+D,by positivity,fun x => ?_⟩
  rw [mul_sub]
  exact (abs_sub _ _).trans (add_le_add (h _) (h' _))

lemma mul (hf : Decay f) (a : ℝ) : Decay (fun x => a*f x) := by
  intro k
  obtain ⟨C,hC,h⟩ := hf k
  refine ⟨|a| * C,by positivity,fun x => ?_⟩
  rw [mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma shift (hf : Decay f) : Decay (fun x => x*f x) := by
  intro k
  simpa only [pow_succ,mul_assoc] using hf (k+1)

end Decay

lemma pdf_decay : Decay pdf := by
  intro k
  have hm := mass_pos
  refine ⟨(1 + 2^k*(k.factorial:ℝ))/mass,by positivity,fun x => ?_⟩
  have hb := bell_pos x
  rw [pdf,← mul_div_assoc,abs_div,abs_of_pos hm,abs_mul,abs_of_pos hb,abs_pow]
  apply div_le_div_of_nonneg_right _ hm.le
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ x^2/2 by positivity) k
  have ht : |x|^(2*k)*bell x ≤ 2^k*(k.factorial:ℝ) := by
    rw [pow_mul,sq_abs,bell,show -(1/2:ℝ)*x^2 = -(x^2/2) by ring,
      Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    rw [div_pow] at he
    field_simp at he
    linarith
  rcases le_total |x| 1 with h|h
  · have hu : bell x ≤ 1 := by
      rw [bell,Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    exact ((mul_le_of_le_one_left hb.le (pow_le_one₀ (abs_nonneg _) h)).trans hu).trans
      (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (show k ≤ 2*k by omega)) hb.le).trans
    (ht.trans (le_add_of_nonneg_left zero_le_one))

lemma pdf_pos (x : ℝ) : 0 < pdf x := div_pos (bell_pos _) mass_pos

lemma upper_nn (x : ℝ) : 0 ≤ upper x := div_nonneg (area_nn _) mass_pos.le

lemma upper_symm (x : ℝ) : upper x + upper (-x) = 1 := by
  rw [upper,upper,← add_div,area_sum,div_self mass_pos.ne']

lemma upper_le (x : ℝ) : upper x ≤ 1 := by linarith [upper_symm x,upper_nn (-x)]

lemma upper_zero : upper 0 = 1/2 := by
  have h := upper_symm 0
  rw [neg_zero] at h
  linarith

lemma psi_eq (x : ℝ) : psi x = pdf x - x*upper x := by
  rw [psi,m1,bell_neg,pdf,upper]
  ring

lemma hermite_decay : Decay hermite := pdf_decay.shift

lemma pdf_deriv (x : ℝ) : HasDerivAt pdf (-hermite x) x := by
  apply ((bell_deriv x).div_const mass).congr_deriv
  rw [hermite,pdf]
  ring

lemma upper_deriv (x : ℝ) : HasDerivAt upper (-pdf x) x := by
  have h := (area_deriv (-x)).comp x (hasDerivAt_id' x).neg
  apply (h.div_const mass).congr_deriv
  rw [pdf,bell_neg]; ring

lemma psi_deriv (x : ℝ) : HasDerivAt psi (-upper x) x := by
  have h := (m1_deriv (-x)).comp x (hasDerivAt_id' x).neg
  apply (h.div_const mass).congr_deriv
  rw [upper]; ring

end
end Energy.Gaussian

/-! The correction that cancels the third-order term. Its two
coefficients have different origins. -/

namespace Energy.Gaussian
noncomputable section

def h₁ (x : ℝ) := pdf x - x*hermite x

def bias (A B x : ℝ) : ℝ := B*upper x - (5*A/12)*hermite x
def b₁ (A B x : ℝ) : ℝ := (-B)*pdf x - (5*A/12)*h₁ x
def b₂ (A B x : ℝ) : ℝ := (5*A/6)*hermite x - x*b₁ A B x
def b₃ (A B x : ℝ) : ℝ := (5*A/6)*h₁ x - (b₁ A B x + x*b₂ A B x)

lemma h₁_decay : Decay h₁ := pdf_decay.sub hermite_decay.shift

lemma hermite_deriv (x : ℝ) : HasDerivAt hermite (h₁ x) x := by
  apply ((hasDerivAt_id' x).mul (pdf_deriv x)).congr_deriv
  rw [h₁]; ring

lemma h₁_deriv (x : ℝ) : HasDerivAt h₁ (-(2*hermite x + x*h₁ x)) x := by
  apply ((pdf_deriv x).sub ((hasDerivAt_id' x).mul (hermite_deriv x))).congr_deriv
  ring

lemma Decay.add {f g : ℝ → ℝ} (hf : Decay f) (hg : Decay g) :
    Decay (fun x => f x + g x) := by simpa using hf.sub (hg.mul (-1))

variable (A B : ℝ)

lemma b₁_decay : Decay (b₁ A B) := (pdf_decay.mul _).sub (h₁_decay.mul _)
lemma b₂_decay : Decay (b₂ A B) :=
  (hermite_decay.mul _).sub (b₁_decay A B).shift
lemma b₃_decay : Decay (b₃ A B) :=
  (h₁_decay.mul _).sub ((b₁_decay A B).add (b₂_decay A B).shift)

lemma bias_deriv (x : ℝ) : HasDerivAt (bias A B) (b₁ A B x) x := by
  apply (((upper_deriv x).const_mul B).sub ((hermite_deriv x).const_mul (5*A/12))).congr_deriv
  rw [b₁]; ring

lemma b₁_deriv (x : ℝ) : HasDerivAt (b₁ A B) (b₂ A B x) x := by
  apply (((pdf_deriv x).const_mul (-B)).sub ((h₁_deriv x).const_mul (5*A/12))).congr_deriv
  rw [b₂,b₁,hermite]
  ring

lemma b₂_deriv (x : ℝ) : HasDerivAt (b₂ A B) (b₃ A B x) x := by
  apply (((hermite_deriv x).const_mul (5*A/6)).sub
    ((hasDerivAt_id' x).mul (b₁_deriv A B x))).congr_deriv
  rw [b₃]; ring

theorem bias_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |bias A B x| ≤ M := by
  obtain ⟨C,hC,h⟩ := (hermite_decay.mul (5*A/12)).bound
  refine ⟨|B|+C,by positivity,fun x => (abs_sub _ _).trans (add_le_add ?_ (h x))⟩
  rw [abs_mul,abs_of_nonneg (upper_nn _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (upper_le _)

end
end Energy.Gaussian
