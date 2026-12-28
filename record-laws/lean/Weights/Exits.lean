module

public import Weights.MomentGen

/-! An exponential barrier that also vanishes at the lower absorbing boundary. The second exponent avoids any symmetry assumption. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2

namespace Crossing

variable {t a b : ℝ} {n : ℕ}

def ramp (t a : ℝ) := exp (t*(a+1)) - exp (-2*t*(a+1))

lemma ramp_nn (ht : 0 ≤ t) (ha : -1 ≤ a) : 0 ≤ ramp t a := by
  unfold ramp
  rw [sub_nonneg,exp_le_exp]
  nlinarith

lemma small_exp {x : ℝ} (hx : |x| ≤ 1) :
    exp x ≤ 1+x+x^2 ∧ 1-2*x+x^2 ≤ exp (-2*x) := by
  have h := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  refine ⟨by linarith,?_⟩
  rw [show -2*x = -x + -x by ring,exp_add]
  nlinarith [(abs_le.mp hx).2,add_one_le_exp (-x)]

lemma start (ht : 0 ≤ t) (ha : 0 ≤ a) (ht' : t*(a+1) ≤ 1) :
    ramp t a ≤ 4*(t*(a+1)) := by
  have hh : 0 ≤ t*(a+1) := by positivity
  have he := small_exp (show |t*(a+1)| ≤ 1 by rwa [abs_of_nonneg hh])
  unfold ramp
  rw [mul_assoc (-2:ℝ)]
  linarith [he.1,he.2]

lemma finish (ht : 0 ≤ t) (hb : 1 ≤ t*b) (ha : b ≤ a) : exp (t*b) ≤ 2*ramp t a := by
  have hu : t*b ≤ t*(a+1) := by nlinarith
  have he := exp_le_exp.mpr hu
  have hl : exp (-2*t*(a+1)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold ramp
  linarith [add_one_le_exp (t*b)]

lemma centered (ht : 0 ≤ t) (hu : t ≤ 1) :
    mg Rates.slope t ≤ exp (t^2) ∧ mg Rates.slope t ≤ mg Rates.slope (-2*t) := by
  let q := Rates.slope
  have hp : 0 < q := slope_bias.1
  have hd : 0 < 1-q := slope_bias.compl.1
  have hx : |t*(1-q)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hy : |t*(0-q)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h0 := small_exp hx
  have h1 := small_exp hy
  have hh := add_le_add (mul_le_mul_of_nonneg_left h0.1 hp.le)
    (mul_le_mul_of_nonneg_left h1.1 hd.le)
  unfold mg
  change q*exp (t*(1-q))+(1-q)*exp (t*(0-q)) ≤ _ ∧
    q*exp (t*(1-q))+(1-q)*exp (t*(0-q)) ≤ q*exp (-2*t*(1-q))+(1-q)*exp (-2*t*(0-q))
  rw [mul_assoc (-2:ℝ) t,mul_assoc (-2:ℝ) t]
  constructor
  · apply hh.trans
    have hx' : (t*(1-q))^2 ≤ t^2 := by
      rw [sq_le_sq,abs_of_nonneg ht,abs_of_nonneg (by positivity : 0 ≤ t*(1-q))]
      nlinarith
    have hy' : (t*(0-q))^2 ≤ t^2 := by
      rw [sq_le_sq,abs_of_nonneg ht,abs_le]; constructor <;> nlinarith
    linarith only [mul_le_mul_of_nonneg_left hx' hp.le,
      mul_le_mul_of_nonneg_left hy' hd.le,add_one_le_exp (t^2)]
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_left h0.2 hp.le,mul_le_mul_of_nonneg_left h1.2 hd.le]

lemma step (ht : 0 ≤ t) (hu : t ≤ 1) (ha : 0 ≤ a) :
    Rates.slope * ramp t (a+(1-Rates.slope)) +
      (1-Rates.slope)*ramp t (a+(0-Rates.slope)) ≤ exp (t^2)*ramp t a := by
  have he (x : ℝ) : ramp t (a+x) =
      exp (t*(a+1))*exp (t*x) - exp (-2*t*(a+1))*exp (-2*t*x) := by
    rw [ramp,show a+x+1=a+1+x by ring,mul_add,mul_add (-2*t),exp_add,exp_add]
  rw [he,he]
  have h := mul_le_mul_of_nonneg_left (centered ht hu).2 (exp_pos (-2*t*(a+1))).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (centered ht hu).1 (ramp_nn ht (by linarith : -1 ≤ a)))
  unfold mg ramp at *
  linarith only [h]

end Crossing

end
end Collatz.Weights
