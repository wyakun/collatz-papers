module

public import Energy.Increment.Jet

@[expose] public section

/-! A two-term normal approximation after adding an independent
Gaussian of variance at least the depth, in units of the gap variance.
This will also give a lower bound for the unsmoothed distance. -/

namespace Energy.Increment
open Edge Gaussian Real Finset
noncomputable section

def displacement (d m : ℕ) := avg d m id

def slopeAt (t w : ℝ) := -(t*pdf (t*w))

def tangent (u t s w z : ℝ) := smooth u t w z - slopeAt s w * z

lemma slope_lipschitz : ∃ A : ℝ, 0 ≤ A ∧ ∀ w t s : ℝ,
    |slopeAt t w - slopeAt s w| ≤ A * |t-s| := by
  obtain ⟨A,hA,ha⟩ := h₁_decay.bound
  refine ⟨A,hA,fun w t s => ?_⟩
  have hg (z : ℝ) : HasDerivAt (fun r => slopeAt r w) (-h₁ (z*w)) z := by
    apply ((hasDerivAt_id' z).mul
      ((pdf_deriv (z*w)).comp z ((hasDerivAt_id' z).mul_const w))).neg.congr_deriv
    simp only [Function.comp_apply,h₁]
    ring
  exact Gaussian.local_bound t s hg (fun z _ => by rw [abs_neg]; exact ha _)

lemma shift_lipschitz : ∃ A : ℝ, 0 ≤ A ∧ ∀ w t z : ℝ,
    |slopeAt t (w+z) - slopeAt t w| ≤ A * t^2 * |z| := by
  obtain ⟨A,hA,ha⟩ := hermite_decay.bound
  refine ⟨A,hA,fun w t z => ?_⟩
  have hg (x : ℝ) : HasDerivAt (slopeAt t) (t^2*hermite (t*x)) x := by
    apply (((pdf_deriv (t*x)).comp x ((hasDerivAt_id' x).const_mul t)).const_mul t).neg.congr_deriv
    ring
  have hh := Gaussian.local_bound (C := A*t^2) (w+z) w hg (by
    intro x _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (t^2)]
    exact mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _))
  rw [add_sub_cancel_left] at hh
  exact hh

lemma tangent_deriv (u t s w z : ℝ) : HasDerivAt (tangent u t s w)
    (slopeAt t (w+z) - (5/12)*u*t^4*h₂ (t*(w+z)) - slopeAt s w) z := by
  have hg := ((hasDerivAt_id' z).const_add w).const_mul t
  apply (((upper_deriv (t*(w+z))).comp z hg).sub
    (((h₁_deriv (t*(w+z))).comp z hg).const_mul (5/12*u*t^3))).sub
      ((hasDerivAt_id' z).const_mul (slopeAt s w)) |>.congr_deriv
  unfold slopeAt h₂
  ring

lemma tangent_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ u t s w r : ℝ,
    0 ≤ u → u*t^2 ≤ 1 → t^2 ≤ r → |t-s| ≤ scale j*r →
    SlopeBound j (tangent u t s w) (C*r*scale j) := by
  obtain ⟨A,hA,ha⟩ := slope_lipschitz
  obtain ⟨B,hB,hb⟩ := shift_lipschitz
  obtain ⟨D,hD,hd⟩ := h₂_decay.bound
  have hr := rangeSlope_pos
  refine ⟨B*rangeSlope+A+D,by positivity,fun j u t s w r hu ht ht' hs =>
    ⟨_,tangent_deriv u t s w,fun z hz => ?_⟩⟩
  have h0 := (sq_nonneg t).trans ht'
  have h1 := (ha w t s).trans (mul_le_mul_of_nonneg_left hs hA)
  have h2 := (hb w t z).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ht' hB) hz (abs_nonneg _) (by positivity))
  have h3 : |(5/12)*u*t^4*h₂ (t*(w+z))| ≤ D*r*scale j := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 5/12*u*t^4 by positivity)]
    apply (mul_le_mul_of_nonneg_left (hd _) (by positivity)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (scale_one j))
    rw [mul_comm D]
    apply mul_le_mul_of_nonneg_right _ hD
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t),sq_nonneg t,ht']
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

lemma unit_change {M j : ℕ} (h : j < M) :
    |unit (M-j) - unit M| ≤ scale j * unit (M-j)^2 := by
  have hn : 1 ≤ ((M-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ M-j)
  have hc : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hp : 1 ≤ √((M-j:ℕ):ℝ) := Real.one_le_sqrt.mpr hn
  have hq : 1 ≤ √(M:ℝ) := Real.one_le_sqrt.mpr hc
  have hs : √((M-j:ℕ):ℝ) ≤ √(M:ℝ) := sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
  have h₁ : 0 < √((M-j:ℕ):ℝ) := by linarith
  have h₂ : 0 < √(M:ℝ) := by linarith
  have he : √(M:ℝ)^2 - √((M-j:ℕ):ℝ)^2 = j := by
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity),Nat.cast_sub h.le];ring
  have hb : √(M:ℝ) - √((M-j:ℕ):ℝ) ≤ scale j := by
    unfold scale
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ √(M:ℝ) + √((M-j:ℕ):ℝ) - 1 by linarith)]
  unfold unit
  rw [abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ h₂ h₁).mpr hs))]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb h₁.le,
    mul_le_mul_of_nonneg_left hs (scale_pos j).le]

def stage (m M j : ℕ) (w : ℝ) := tangent (m-j:ℕ) (unit (M-j)) (unit M) w

lemma unit_step {n : ℕ} (hn : 0 < n) : dilation (unit (n+1)^2) * unit (n+1) = unit n := by
  rw [scale_eq hn,unit,unit]
  field_simp

lemma unit_bound {m M j : ℕ} (hj : j < m) (hM : 2*m ≤ M) :
    unit (M-j)^2 ≤ 1/2 ∧ unit (M-j)^2 ≤ (m:ℝ)⁻¹ ∧
    ((m-j:ℕ):ℝ)*unit (M-j)^2 ≤ 1 := by
  have hk : (0:ℝ) < ((M-j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < M-j)
  have hu : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [unit_sq]
  refine ⟨?_,(inv_le_inv₀ hk hu).mpr (Nat.cast_le.mpr (by omega)),?_⟩
  · rw [one_div,inv_le_inv₀ hk (by norm_num)]
    exact_mod_cast (by omega : 2 ≤ M-j)
  rw [← div_eq_mul_inv,div_le_one hk]
  exact Nat.cast_le.mpr (by omega)

lemma stage_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ m M j : ℕ, j < m → 2*m ≤ M → ∀ w,
    SlopeBound j (stage m M j w) (C*(m:ℝ)⁻¹*scale j) := by
  obtain ⟨C,hC,h⟩ := tangent_bound
  refine ⟨C,hC,fun m M j hj hM w => ?_⟩
  obtain ⟨_,hs,hu⟩ := unit_bound hj hM
  apply h _ _ _ _ _ _ (by positivity) hu hs
  exact (unit_change (by omega : j < M)).trans (mul_le_mul_of_nonneg_left hs (scale_pos j).le)

lemma stage_residual : ∃ C : ℝ, 0 ≤ C ∧ ∀ m M j : ℕ, j < m → 2*m ≤ M → ∀ w z,
    |step (stage m M j w) z - stage m M (j+1) w z| ≤ C*((m:ℝ)⁻¹)^2 := by
  obtain ⟨C,hC,h⟩ := smooth_step
  refine ⟨C,hC,fun m M j hj hM w z => ?_⟩
  obtain ⟨ht,hs,hu⟩ := unit_bound hj hM
  have he : dilation (unit (M-j)^2)*unit (M-j) = unit (M-(j+1)) := by
    rw [show M-j=M-(j+1)+1 by omega]
    exact unit_step (by omega)
  have ha : ((m-j:ℕ):ℝ) = ((m-(j+1):ℕ):ℝ) + 1 := by
    rw [show m-j=m-(j+1)+1 by omega,Nat.cast_add,Nat.cast_one]
  have hb := h (m-(j+1):ℕ) (unit (M-j)) w z (by positivity)
    (unit_pos (by omega)).le ht ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : m-(j+1) ≤ m-j)) (sq_nonneg _)).trans hu)
  rw [he,← ha,show unit (M-j)^4=(unit (M-j)^2)^2 by ring] at hb
  unfold stage tangent
  rw [step_linear,sub_sub_sub_cancel_right]
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hs 2) hC)

lemma smoothed_bound (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d m M : ℕ, 0 < m → 2*m ≤ M → ∀ w : ℝ,
      |avg d m (stage m M m w) - avg d 0 (stage m M 0 w)| ≤ C / m := by
  obtain ⟨e,he,he',h⟩ := deviations hm hp
  obtain ⟨A,hA,ha⟩ := stage_bound
  obtain ⟨B,hB,hb⟩ := stage_residual
  have hu : 0 ≤ ∑' i, e i := tsum_nonneg he'
  refine ⟨A*(∑' i, e i)+B,by positivity,fun d m M h0 hM w => ?_⟩
  let a (j : ℕ) := avg d j (stage m M j w)
  have hs (j : ℕ) (hj : j ∈ range m) :
      |a (j+1) - a j| ≤ A*(m:ℝ)⁻¹*e j + B*((m:ℝ)⁻¹)^2 := by
    have hj' := mem_range.mp hj
    have h₁ := h d j _ _ (by positivity) (ha _ _ _ hj' hM w)
    have h₂ := avg_bound d (j+1) (g := fun z =>
      step (stage m M j w) z - stage m M (j+1) w z) (hb _ _ _ hj' hM w)
    rw [avg_sub] at h₂
    unfold deviation at h₁
    unfold a
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  change |a m - a 0| ≤ _
  rw [← sum_range_sub a]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hs).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (he.summable.sum_le_tsum _ (fun i _ => he' i)) (by positivity)) le_rfl).trans_eq
  field_simp

/-- Averaging a translated normal survival function. -/
def smoothed (d m M : ℕ) (w : ℝ) := avg d m (fun z => upper (unit (M-m)*(w+z)))

theorem smoothing (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d m M : ℕ, 0 < m → 2*m ≤ M → ∀ w : ℝ,
      |smoothed d m M w - (upper (unit M*w) - unit M*pdf (unit M*w)*displacement d m
        - (5/12)*m*unit M^3*h₁ (unit M*w))| ≤ C / m := by
  obtain ⟨C,hC,h⟩ := smoothed_bound hm hp
  refine ⟨C,hC,fun d m M h0 hM w => ?_⟩
  have hs := h d m M h0 hM w
  have hh : avg d m (stage m M m w) = smoothed d m M w - slopeAt (unit M) w * displacement d m := by
    unfold stage tangent smooth
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    rw [avg_sub,avg_mul]
    rfl
  rw [hh,avg_zero] at hs
  simp only [stage,tangent,smooth,Nat.sub_zero,add_zero,mul_zero,sub_zero,slopeAt] at hs
  convert hs using 2
  ring

end
end Energy.Increment
