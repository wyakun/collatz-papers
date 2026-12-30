module

public import Energy.Increment.Jet

@[expose] public section

/-! Local Taylor estimates on the lattice, with polynomial decay in
the standardized position. The expansion is for a strict cut. -/

namespace Energy.Increment.Grid
open Gaussian Real
noncomputable section

variable {f : ℝ → ℝ}

def denom (x : ℝ) := 6+x^2
def guard (x : ℝ) := (1+|x|)*denom x

lemma denom_pos (x : ℝ) : 0 < denom x := by unfold denom;positivity
lemma guard_pos (x : ℝ) : 0 < guard x := mul_pos (by positivity) (denom_pos x)

lemma compare_guard (x z : ℝ) (h : |x-z| ≤ 2) : guard x ≤ 100*(1+z^4) := by
  have hu : |x| ≤ 3+z^2 := by
    have hp : |z| ≤ 1+z^2 := by nlinarith [sq_abs z,sq_nonneg (|z|-1)]
    linarith [show |x| ≤ |x-z|+|z| by simpa using abs_add_le (x-z) z]
  have hv : 6+x^2 ≤ 14+2*z^2 := by
    have hk : (x-z)^2 ≤ 4 := by nlinarith [sq_abs (x-z),abs_nonneg (x-z)]
    nlinarith [sq_nonneg (x-2*z)]
  apply (mul_le_mul (show 1+|x| ≤ 4+z^2 by linarith) hv (by positivity) (by positivity)).trans
  nlinarith [sq_nonneg (z^2-1),show 0 ≤ z^4 by positivity]

lemma decay_near (h : Decay f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x z, |x-z| ≤ 2 →
    |f z| ≤ M / guard x := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := h 4
  refine ⟨100*(A+B),by positivity,fun x z hz => ?_⟩
  rw [le_div_iff₀ (guard_pos x)]
  apply (mul_le_mul_of_nonneg_left (compare_guard x z hz) (abs_nonneg _)).trans
  have hu := hb z
  rw [abs_mul,abs_of_nonneg (show 0 ≤ z^4 by positivity)] at hu
  linarith only [ha z,hu]

def corr (z : ℝ) := 5/6*h₁ z - 3/2*pdf z
def c₁ (z : ℝ) := 5/6*h₂ z + 3/2*hermite z
def c₂ (z : ℝ) := 5/6*h₃ z + 3/2*h₁ z
def c₃ (z : ℝ) := 5/6*h₄ z + 3/2*h₂ z

lemma corr_decay : Decay corr := (h₁_decay.mul _).sub (pdf_decay.mul _)
lemma c₁_decay : Decay c₁ := (h₂_decay.mul _).add (hermite_decay.mul _)
lemma c₂_decay : Decay c₂ := (h₃_decay.mul _).add (h₁_decay.mul _)
lemma c₃_decay : Decay c₃ := (h₄_decay.mul _).add (h₂_decay.mul _)

lemma corr_deriv (z : ℝ) : HasDerivAt corr (c₁ z) z := by
  apply (((h₁_deriv z).const_mul (5/6)).sub ((pdf_deriv z).const_mul (3/2))).congr_deriv
  unfold c₁ h₂
  ring

lemma c₁_deriv (z : ℝ) : HasDerivAt c₁ (c₂ z) z :=
  ((h₂_deriv z).const_mul (5/6)).add ((hermite_deriv z).const_mul (3/2))

lemma c₂_deriv (z : ℝ) : HasDerivAt c₂ (c₃ z) z :=
  ((h₃_deriv z).const_mul (5/6)).add ((h₁_deriv z).const_mul (3/2))

def approx (t z : ℝ) := upper z + t*corr z

def jet (t z d : ℝ) := -d*pdf z + d^2/2*hermite z + d^3/6*h₁ z +
  t*(d*c₁ z + d^2/2*c₂ z)

lemma taylor : ∃ C : ℝ, 0 ≤ C ∧ ∀ t z d, 0 ≤ t → 3*t ≤ 1 → |d| ≤ 3*t →
    |approx t (z+d)-approx t z - jet t z d| ≤ C*t^4/guard z := by
  obtain ⟨A,hA,ha⟩ := decay_near h₂_decay
  obtain ⟨B,hB,hb⟩ := decay_near c₃_decay
  refine ⟨81*A+27*B,by positivity,fun t z d ht ht' hd => ?_⟩
  have hp := guard_pos z
  have hz (u : ℝ) (hu : |z+d-u| ≤ |d|) : |z-u| ≤ 2 := by
    have hd' := abs_le.mp hd
    rw [abs_le] at hu ⊢
    constructor <;> linarith
  have hn (v : ℝ) : HasDerivAt (fun s => -pdf s) (hermite v) v := by
    simpa only [Pi.neg_def,neg_neg] using (pdf_deriv v).neg
  have h₁' (x : ℝ) : HasDerivAt h₁ (h₂ x) x := h₁_deriv x
  have h1 := taylor_four_on upper_deriv hn hermite_deriv h₁' (by positivity : 0 ≤ A/guard z)
    z d (fun u hu => ha z u (hz u hu))
  have h2 := taylor_three_on corr_deriv c₁_deriv c₂_deriv (by positivity : 0 ≤ B/guard z)
    z d (fun u hu => hb z u (hz u hu))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 4)
    (by positivity))
  rw [abs_le] at h3 h2
  have h6 := h2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 3)
    (by positivity))
  have h7 := (neg_le_neg (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hd 3) (by positivity : 0 ≤ B/guard z))).trans h2.1
  unfold approx jet
  rw [show (81*A+27*B)*t^4/guard z = A/guard z*(3*t)^4+t*(B/guard z*(3*t)^3) by ring,
    abs_le]
  constructor <;> linarith only [h3,mul_le_mul_of_nonneg_left h6 ht,mul_le_mul_of_nonneg_left h7 ht]

end
end Energy.Increment.Grid
