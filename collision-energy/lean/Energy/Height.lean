module

public import Energy.Inputs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Energy.Clipping
public import Energy.Limits
public import Energy.Moment.Upgrade

@[expose] public section

/-! Drift on the logarithmic scale. -/

namespace Energy.Height
noncomputable section
open Real

def a : ℝ := log 2
def b : ℝ := log (3/2)

lemma a_pos : 0 < a := log_pos (by norm_num)
lemma b_pos : 0 < b := log_pos (by norm_num)
lemma drift_eq : drift = b - a/3 := by
  rw [drift,a,b,log_div (by norm_num) (by norm_num)]
  ring

theorem drift_pos : 0 < drift := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (3/2)^3)
  rw [log_pow] at h
  push_cast at h
  rw [drift_eq,a,b]; linarith

end
end Energy.Height

/-! An exponential barrier on the half-line. -/

namespace Energy.Height
noncomputable section
open Real

def wall (u : ℝ) (x : ℝ) := exp (-(u*x))

lemma wall_nn (u x : ℝ) : 0 ≤ wall u x := (exp_pos _).le

lemma wall_mono {u x y : ℝ} (hu : 0 < u) (h : x ≤ y) : wall u y ≤ wall u x :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hu.le))

lemma wall_balance (u x : ℝ) :
    3*drift*u * wall u x ≤ wall u (x+a) + 3*wall u (x-b) - 4*wall u x := by
  have he : 3*drift*u ≤ exp (-(u*a)) + 3*exp (u*b) - 4 := by
    rw [drift_eq]
    linarith [Real.add_one_le_exp (-(u*a)),Real.add_one_le_exp (u*b)]
  have h1 : wall u (x+a) = exp (-(u*a)) * wall u x := by
    unfold wall; rw [← Real.exp_add]; congr 1; ring
  have h2 : wall u (x-b) = exp (u*b) * wall u x := by
    unfold wall; rw [← Real.exp_add]; congr 1; ring
  rw [h1,h2]
  linarith [mul_le_mul_of_nonneg_right he (wall_nn u x)]

end
end Energy.Height

/-! Capped energy and its complementary part on the log scale. -/

namespace Energy.Height
noncomputable section
open Real

def window (n : ℕ) (x : ℝ) := cappedMean n (exp x)
def excess (n : ℕ) (x : ℝ) := collision n - window n x
def charge (n : ℕ) (x : ℝ) := rowMean n (spillRow n (exp x))
def alpha := slope / drift

lemma alpha_pos (hm : Mixing) (hp : PairMoment) : 0 < alpha :=
  div_pos (slope_pos hm hp) drift_pos

lemma alpha_drift : alpha * drift = slope := div_mul_cancel₀ _ drift_pos.ne'

lemma window_nn (n : ℕ) (x : ℝ) : 0 ≤ window n x :=
  mean_nonneg _ fun _ => le_min (sq_nonneg _) (sq_nonneg _)

lemma window_le (n : ℕ) (x : ℝ) : window n x ≤ exp x ^ 2 :=
  (mean_le n (f := fun i => capped (exp x) (rho n i)) (fun _ => min_le_right _ _)).trans_eq
    (mean_const _ _)

lemma window_mono (n : ℕ) : Monotone (window n) := by
  intro x y h
  exact mean_le _ (fun i => min_le_min_left _ (pow_le_pow_left₀
    (exp_pos x).le (Real.exp_le_exp.mpr h) 2))

lemma window_end {n : ℕ} {x : ℝ} (hx : (n:ℝ)*log 3 ≤ x) :
    window n x = collision n := by
  have hs : (3:ℝ)^n ≤ exp x := by
    simpa [exp_nat_mul,exp_log] using Real.exp_le_exp.mpr hx
  have he (i : ℕ) : capped (exp x) (rho n i) = rho n i ^ 2 :=
    min_eq_left (pow_le_pow_left₀ (rho_nonneg n i) ((rho_le _ _).trans hs) _)
  simp only [window,cappedMean,he,collision]

theorem excess_balance (n : ℕ) (x : ℝ) :
    4*excess (n+1) x - excess (n+1) (x+a) - 3*excess n (x-b) = charge n x := by
  have h := capped_balance n (exp x)
  have h1 : exp (x+a) = 2*exp x := by
    rw [a,Real.exp_add,exp_log (by norm_num),mul_comm]
  have h2 : exp (x-b) = 2/3*exp x := by
    rw [b,Real.exp_sub,exp_log (by norm_num)]
    ring
  rw [increment] at h
  unfold excess charge window
  rw [h1,h2]
  linarith

theorem charge_nn (n : ℕ) (x : ℝ) : 0 ≤ charge n x :=
  mean_nonneg _ fun _ => (spill_bounds (rho_nonneg _ _) (rho_nonneg _ _)).1

theorem charge_decay (hp : PairMoment) :
    ∃ u : ℝ, 0 < u ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, 0 ≤ x → charge n x ≤ C*exp (-(u*x)) := by
  obtain ⟨δ,hδ,B,hB,h⟩ := hp
  refine ⟨δ/(1+δ),by positivity,18+3*B,by positivity,fun n x hx => ?_⟩
  have hR : 1 ≤ exp (x/(1+δ)) := Real.one_le_exp_iff.mpr (by positivity)
  apply (spill_estimate (exp_pos x) hR hδ n (h n)).trans_eq
  rw [mul_div_assoc,← Real.exp_sub,one_div,← Real.exp_mul,← exp_neg,
    show x/(1+δ)-x = -(δ/(1+δ)*x) by field_simp;ring,
    show x/(1+δ)*δ = δ/(1+δ)*x by ring]
  ring

lemma energy_offset (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |collision n - slope*n| ≤ C := by
  obtain ⟨C,hC,he⟩ := energy_rapid hm hp 0
  refine ⟨C+|intercept|,by positivity,fun n => ?_⟩
  have h := he n
  rw [pow_zero,mul_one] at h
  rw [show collision n - slope*n = collision n - (slope*n+intercept) + intercept by ring]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

end
end Energy.Height

/-! Exact relation between the strict upper mass and the capped moment. -/

namespace Energy.Height
noncomputable section
open Real

def above (n : ℕ) (x : ℝ) :=
  rowMean n (fun i => if exp x < rho n i then rho n i ^ 2 else 0)

theorem excess_eq (n : ℕ) (x : ℝ) :
    excess n x = rowMean n (fun i => max (rho n i ^ 2 - (exp x)^2) 0) := by
  unfold excess collision window cappedMean
  rw [← mean_sub]
  congr 1
  funext i
  unfold capped
  rcases le_total (rho n i ^ 2) ((exp x)^2) with h|h
  · rw [min_eq_left h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

theorem above_eq (n : ℕ) (x : ℝ) :
    above n x = excess n x + (exp x)^2 * exceed n (exp x) := by
  unfold above excess collision window cappedMean exceed
  rw [← mean_sub,← mean_mul,← mean_add]
  congr 1
  funext i
  simp only [capped]
  split
  · rename_i h
    rw [min_eq_right (pow_le_pow_left₀ (exp_pos _).le h.le _)]
    ring
  rename_i h
  rw [min_eq_left (pow_le_pow_left₀ (rho_nonneg _ _) (le_of_not_gt h) _)]
  ring

lemma above_nn (n : ℕ) (x : ℝ) : 0 ≤ above n x := by
  apply mean_nonneg
  intro i
  split <;> positivity

lemma above_le (n : ℕ) (x : ℝ) : above n x ≤ collision n := by
  apply mean_le
  intro i
  split
  · exact le_rfl
  exact sq_nonneg _

end
end Energy.Height

/-! Distribution functions on the logarithmic scale. -/

namespace Energy.Height
noncomputable section
open Real

def survivor (n : ℕ) (x : ℝ) := above n x / collision n
def reference (n : ℕ) (x : ℝ) :=
  max (drift*n - max x 0) 0 / (drift*n)
def distance (n : ℕ) (x : ℝ) := |survivor n x - reference n x|
def kolmogorov (n : ℕ) := ⨆ x : ℝ, distance n x

lemma ref_bounds (n : ℕ) (x : ℝ) : 0 ≤ reference n x ∧ reference n x ≤ 1 := by
  have hp := drift_pos
  rw [reference]
  by_cases h : n = 0
  · simp [h]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (max_le ?_ (by positivity))⟩
  exact sub_le_self _ (le_max_right _ _)

lemma ref_nonpos {n : ℕ} (hn : 0 < n) {x : ℝ} (h : x ≤ 0) :
    reference n x = 1 := by
  have hp := drift_pos
  rw [reference,max_eq_right h,sub_zero,max_eq_left (by positivity),div_self (by positivity)]

lemma distance_le (n : ℕ) (x : ℝ) : distance n x ≤ 1 := by
  have hp := zero_lt_one.trans_le (collision_one_le n)
  obtain ⟨h1,h2⟩ := ref_bounds n x
  have h3 : 0 ≤ survivor n x := div_nonneg (above_nn _ _) hp.le
  have h4 : survivor n x ≤ 1 := (div_le_one hp).mpr (above_le n x)
  rw [distance,abs_le]
  constructor <;> linarith

lemma at_edge (n : ℕ) : distance n (drift*n) = survivor n (drift*n) := by
  have hp := drift_pos
  rw [distance,reference,max_eq_left (by positivity : 0 ≤ drift*n),sub_self,max_self,zero_div,
    sub_zero,survivor,abs_of_nonneg (div_nonneg (above_nn _ _) (zero_le_one.trans (collision_one_le _)))]

lemma scaled_ref {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    slope*n * reference n x = alpha * max (drift*n - x) 0 := by
  have hp := drift_pos
  rw [reference,max_eq_left hx,alpha]
  field_simp

lemma below_zero {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≤ 0) :
    collision n * distance n x ≤ 1 := by
  have hc := zero_lt_one.trans_le (collision_one_le n)
  have h1 := above_le n x
  have h2 : 0 ≤ exceed n (exp x) := by
    apply mean_nonneg; intro i; split <;> norm_num
  have h3 := (window_le n x).trans (pow_le_one₀ (exp_pos x).le (exp_le_one_iff.mpr hx))
  rw [distance,survivor,ref_nonpos hn hx,abs_of_nonpos (sub_nonpos.mpr ((div_le_one hc).mpr h1))]
  rw [mul_neg,mul_sub,mul_div_cancel₀ _ hc.ne',mul_one,above_eq,excess]
  linarith [mul_nonneg (sq_nonneg (exp x)) h2]

end
end Energy.Height

/-! Spread of the tilted logarithmic multiplier. -/

namespace Energy.Height
noncomputable section
open Real

def sigma : ℝ := 2*a/3

theorem sigma_pos : 0 < sigma := by have := a_pos; unfold sigma; positivity

def width (n : ℕ) := sigma * √(n:ℝ)

lemma width_pos {n : ℕ} (hn : 0 < n) : 0 < width n := by
  have := sigma_pos
  unfold width; positivity

end
end Energy.Height
