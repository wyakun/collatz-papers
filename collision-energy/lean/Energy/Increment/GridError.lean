module

public import Energy.Increment.ShiftJet

@[expose] public section

/-! A second-order difference operator from the mass ratio.
The polynomial barrier stays effective even in the tails. -/

namespace Energy.Increment.Grid
open Gaussian Real
noncomputable section

def left (t z : ℝ) := 1-4*t*z
def right (t z : ℝ) := 1-t*z-3*t^2
def op (t : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  left t z * (f (z-3*t)-f z) + right t z * (f (z+3*t)-f z)

def pulse (z : ℝ) := 1/denom z

lemma pulse_unit (z : ℝ) : 0 < pulse z ∧ pulse z ≤ 1 := by
  rw [pulse]
  exact ⟨one_div_pos.mpr (denom_pos z), (div_le_one (denom_pos z)).mpr
    (by unfold denom;linarith [sq_nonneg z])⟩

lemma numerator (z h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1/4) :
    (6+z^2)^2 / 2 ≤
      -h^4 - 5*h^3*z + 3*h^2*z^2 + 13*h*z^3 - 42*h*z + 6*z^4 + 18*z^2 + 36 := by
  have h1 : h^4 ≤ 1 := pow_le_one₀ hh (by linarith)
  have h2 : 5*h^3*z ≤ (1+z^2)/2 := by
    nlinarith [show (5*h^3)^2 ≤ 1 by
      apply pow_le_one₀ (by positivity)
      linarith [pow_le_pow_left₀ hh hh' 3],sq_nonneg (5*h^3-z)]
  have h3 : -(2*(z^4+z^2)) ≤ 13*h*z^3 := by
    have hu := mul_le_mul_of_nonneg_right (show 13*h ≤ 4 by linarith)
      (show 0 ≤ z^4+z^2 by positivity)
    linarith only [hu,mul_nonneg hh (sq_nonneg (z^2+z))]
  have h4 : 42*h*z ≤ 11/2*(z^2+1) := by
    linarith only [mul_nonneg hh (sq_nonneg (z-1)),
      mul_le_mul_of_nonneg_right (show 42*h ≤ 11 by linarith)
        (show 0 ≤ z^2+1 by positivity)]
  linarith only [h1,h2,h3,h4,sq_nonneg z,sq_nonneg (h*z),show 0 ≤ z^4 by positivity]

lemma pulse_step (t z : ℝ) (ht : 0 ≤ t) (hu : 3*t ≤ 1/4) :
    op t pulse z ≤ -(t^2/4)/denom z := by
  have hp := denom_pos z
  have hp' := denom_pos (z-3*t)
  have hp'' := denom_pos (z+3*t)
  have ha : 0 ≤ 3*t := by positivity
  have h1 : denom (z-3*t) ≤ 2*denom z := by
    unfold denom
    nlinarith [sq_nonneg (z+3*t)]
  have h2 : denom (z+3*t) ≤ 2*denom z := by
    unfold denom
    nlinarith [sq_nonneg (z-3*t)]
  have hh := mul_le_mul h1 h2 hp''.le (by positivity)
  have hn := numerator z (3*t) ha hu
  unfold op pulse left right
  rw [mul_comm 3 t] at hp' hp''
  field_simp
  unfold denom at *
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t),
    mul_le_mul_of_nonneg_left hn (sq_nonneg t),mul_nonneg (sq_nonneg t) (sq_nonneg (6+z^2))]

def flaw (z : ℝ) :=
  27/2*(z*h₁ z) - 45/2*(z*c₂ z) - 27/2*hermite z - 9*c₁ z
def nextFlaw (z : ℝ) := -(27/2)*(h₁ z + c₂ z)

lemma flaw_decay : Decay flaw :=
  (((h₁_decay.shift.mul _).sub (c₂_decay.shift.mul _)).sub (hermite_decay.mul _)).sub
    (c₁_decay.mul _)

lemma next_decay : Decay nextFlaw := (h₁_decay.add c₂_decay).mul _

lemma cancellation (t z : ℝ) :
    left t z * jet t z (-(3*t)) + right t z * jet t z (3*t) =
      t^4 * (flaw z + t*nextFlaw z) := by
  unfold left right jet flaw nextFlaw c₁ c₂ h₃ h₂ h₁ hermite
  ring

lemma denom_decay {f : ℝ → ℝ} (h : Decay f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f z| ≤ M/denom z := by
  obtain ⟨A,hA,ha⟩ := decay_near h
  refine ⟨A,hA,fun z => (ha z z (by simp)).trans ?_⟩
  exact div_le_div_of_nonneg_left hA (denom_pos _) (le_mul_of_one_le_left
    (denom_pos _).le (le_add_of_nonneg_right (abs_nonneg _)))

lemma coefficients (t z : ℝ) (ht : 0 ≤ t) (hu : 3*t ≤ 1/4) :
    |left t z| ≤ 2*(1+|z|) ∧ |right t z| ≤ 2*(1+|z|) := by
  have ht' : 3*t^2 ≤ 1 := by nlinarith
  have hz := abs_le.mp (le_refl |z|)
  have h1 := mul_le_mul_of_nonneg_left hz.1 ht
  have h2 := mul_le_mul_of_nonneg_left hz.2 ht
  have h3 := mul_le_mul_of_nonneg_right hu (abs_nonneg z)
  unfold left right
  constructor <;> rw [abs_le] <;> constructor <;> linarith [abs_nonneg z,sq_nonneg t]

lemma residual : ∃ M : ℝ, 0 ≤ M ∧ ∀ t z, 0 ≤ t → 3*t ≤ 1/4 →
    |op t (approx t) z| ≤ M*t^4/denom z := by
  obtain ⟨C,hC,h⟩ := taylor
  obtain ⟨A,hA,ha⟩ := denom_decay flaw_decay
  obtain ⟨B,hB,hb⟩ := denom_decay next_decay
  refine ⟨4*C+A+B,by positivity,fun t z ht hu => ?_⟩
  have hp := denom_pos z
  have he (d c : ℝ) (hd : |d| ≤ 3*t) (hc : |c| ≤ 2*(1+|z|)) :
      |c*(approx t (z+d)-approx t z - jet t z d)| ≤ 2*C*t^4/denom z := by
    rw [abs_mul]
    apply (mul_le_mul hc (h _ _ _ ht (by linarith) hd) (abs_nonneg _) (by positivity)).trans_eq
    unfold guard
    field_simp
  have h₁' := he (-(3*t)) _ (by rw [abs_neg,abs_of_nonneg (by positivity)]) (coefficients t z ht hu).1
  have h₂' := he (3*t) _ (by rw [abs_of_nonneg (by positivity)]) (coefficients t z ht hu).2
  rw [← sub_eq_add_neg] at h₁'
  have h₃' : |t^4 * (flaw z + t*nextFlaw z)| ≤ (A+B)*t^4/denom z := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ t^4 by positivity)]
    have h4 : |t*nextFlaw z| ≤ B/denom z := by
      rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hb _)
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      (ha _) h4)) (by positivity : 0 ≤ t^4)).trans_eq (by ring)
  unfold op
  rw [abs_le] at h₁' h₂' h₃' ⊢
  rw [show (4*C+A+B)*t^4/denom z = 2*(2*C*t^4/denom z)+(A+B)*t^4/denom z by ring]
  constructor <;> linarith only [h₁',h₂',h₃',cancellation t z]

end
end Energy.Increment.Grid
