module

public import Energy.Increment.MomentGap

@[expose] public section

/-! To avoid losing a small power of the depth, keep the quadratic
term when translating the normal approximation. Its deterministic
part cancels the first change of the variance. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

def sizeApprox (t l y : ℝ) := upper y + t/2*corr y - l/2*hermite y

lemma resize : ∃ C : ℝ, 0 ≤ C ∧ ∀ t l y, 0 ≤ t → 0 ≤ l → l ≤ 1/2 →
    |approx (dilation l * t/2) (dilation l*y) - sizeApprox t l y| ≤ C*(l^2+t*l) := by
  obtain ⟨A,hA,ha⟩ := upper_scale
  obtain ⟨B,hB,hb⟩ := dilation_lip corr_deriv c₁_decay
  obtain ⟨D,hD,hd⟩ := corr_decay.bound
  refine ⟨A+B+D,by positivity,fun t l y ht hl hl' => ?_⟩
  obtain ⟨hu,hv,_⟩ := dilation_bounds hl hl'
  have h0 := ha y l hl hl'
  have h1 : |(dilation l-1)*corr (dilation l*y)| ≤ l*D := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_mul hv (hd _) (abs_nonneg _) hl
  have h2 := (hb (dilation l) y hu).trans (mul_le_mul_of_nonneg_left hv hB)
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  rw [approx,sizeApprox,abs_le]
  constructor <;> linarith only [abs_le.mp h0,
    mul_le_mul_of_nonneg_left h3.1 ht,mul_le_mul_of_nonneg_left h3.2 ht,
    mul_le_mul_of_nonneg_left h4.1 ht,mul_le_mul_of_nonneg_left h4.2 ht,
    mul_nonneg hA (mul_nonneg ht hl),mul_nonneg hB (sq_nonneg l),mul_nonneg hD (sq_nonneg l),
    mul_nonneg hB (mul_nonneg ht hl),mul_nonneg hD (mul_nonneg ht hl)]

def secondJet (t k y g : ℝ) :=
  upper y + t*lead g y + t^2/2 * (hermite y*(g^2-k)-c₁ y*g)

lemma translate_size : ∃ C : ℝ, 0 ≤ C ∧ ∀ t k y g R : ℝ, 0 ≤ t → 0 ≤ k → 1 ≤ R →
    k ≤ R → |g| ≤ R →
    |sizeApprox t (k*t^2) (y-t*g) - secondJet t k y g| ≤ C*R^3*t^3 := by
  obtain ⟨A,hA,ha⟩ := h₁_decay.bound
  obtain ⟨B,hB,hb⟩ := c₂_decay.bound
  have h' (z : ℝ) : HasDerivAt (fun x => -pdf x) (hermite z) z := by
    simpa only [Pi.neg_def,neg_neg] using (pdf_deriv z).neg
  refine ⟨A+B+A,by positivity,fun t k y g R ht hk hR hk' hg => ?_⟩
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hd : |-(t*g)| ≤ t*R := by
    rw [abs_neg,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hg ht
  have h0 := (taylor_three upper_deriv h' hermite_deriv hA ha y (-(t*g))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 3) hA)
  have h1 := (taylor_two corr_deriv c₁_deriv hB hb y (-(t*g))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) hB)
  have h2 := Gaussian.local_bound (y-t*g) y hermite_deriv (C := A) (fun z _ => ha z)
  rw [show y-t*g-y = -(t*g) by ring] at h2
  have h3 := abs_le.mp (h2.trans (mul_le_mul_of_nonneg_left hd hA))
  rw [← sub_eq_add_neg] at h0 h1
  rw [sizeApprox,secondJet,lead,abs_le]
  have h4 : k*R ≤ R^3 := by nlinarith [mul_le_mul_of_nonneg_right hk' hr,
    mul_le_mul_of_nonneg_left hR (sq_nonneg R)]
  have h5 : R^2 ≤ R^3 := by nlinarith [mul_le_mul_of_nonneg_left hR (sq_nonneg R)]
  have h6 := abs_le.mp h1
  constructor <;> linarith only [abs_le.mp h0,
    mul_le_mul_of_nonneg_left h6.1 ht,mul_le_mul_of_nonneg_left h6.2 ht,
    mul_le_mul_of_nonneg_left h3.1 (show 0 ≤ k*t^2 by positivity),
    mul_le_mul_of_nonneg_left h3.2 (show 0 ≤ k*t^2 by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ A*t^3 by positivity),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ B*t^3 by positivity),
    mul_nonneg (mul_nonneg hA (pow_nonneg hr 3)) (pow_nonneg ht 3),
    mul_nonneg (mul_nonneg hB (pow_nonneg hr 3)) (pow_nonneg ht 3)]

lemma dilation_depth {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (k:ℝ)*unit (n+k)^2 ≤ 1/2 ∧
    unit n = dilation ((k:ℝ)*unit (n+k)^2)*unit (n+k) := by
  have hn' : (0:ℝ) < n := by positivity
  have hn'' : (0:ℝ) < ((n+k:ℕ):ℝ) := by positivity
  rw [unit_sq,← div_eq_mul_inv]
  constructor
  · rw [div_le_div_iff₀ hn'' (by norm_num),Nat.cast_add]
    linarith [(Nat.cast_le.mpr hk : (k:ℝ) ≤ n)]
  have ht : 1-(k:ℝ)/((n+k:ℕ):ℝ) = (n:ℝ)/((n+k:ℕ):ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  rw [dilation,ht,sqrt_div hn'.le,unit,unit]
  field_simp

lemma rebase : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 0 < n → k ≤ n → ∀ x g R : ℝ,
    1 ≤ R → (k:ℝ) ≤ R → |g| ≤ R →
    |prediction n (x-g)-secondJet (unit (n+k)) k (unit (n+k)*x) g| ≤
      C*R^3*unit (n+k)^3 := by
  obtain ⟨A,hA,ha⟩ := resize
  obtain ⟨B,hB,hb⟩ := translate_size
  refine ⟨2*A+B,by positivity,fun n k hn hk x g R hR hk' hg => ?_⟩
  let t := unit (n+k)
  have ht : 0 < t := unit_pos (by omega)
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by
    exact_mod_cast (by omega : 1 ≤ n+k)))
  have hr := zero_le_one.trans hR
  have h0 := Nat.cast_nonneg (α := ℝ) k
  obtain ⟨hl,hu⟩ := dilation_depth hn hk
  have hx := ha t (k*t^2) (t*x-t*g) ht.le (by positivity) hl
  have hp : prediction n (x-g) = approx (dilation (k*t^2)*t/2) (dilation (k*t^2)*(t*x-t*g)) := by
    rw [prediction,unit_two,hu]
    unfold t
    congr 1
    ring
  rw [hp]
  apply ((abs_sub_le _ _ _).trans
    (add_le_add hx (hb t k (t*x) g R ht.le h0 hR hk' hg))).trans
  have hs : (k:ℝ)^2 ≤ R^3 := by
    have hu := pow_le_pow_left₀ h0 hk' 2
    nlinarith [mul_le_mul_of_nonneg_left hR (sq_nonneg R)]
  have hs' : (k:ℝ) ≤ R^3 := by nlinarith [mul_le_mul_of_nonneg_left hR (sq_nonneg R)]
  have hw := (mul_le_mul hs ht' ht.le (pow_nonneg hr 3))
  change A*((k*t^2)^2+t*(k*t^2)) + B*R^3*t^3 ≤ (2*A+B)*R^3*t^3
  linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ A*t^3 by positivity),
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ A*t^3 by positivity)]

end
end Energy.Increment.Grid
