module

public import Energy.Inputs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Energy.Squares

@[expose] public section

/-! Finite differences of capped moments and strict tails. -/

namespace Energy
open Real
noncomputable section

def capped (t x : ℝ) : ℝ := min (x^2) (t^2)

def cappedMean (n : ℕ) (t : ℝ) : ℝ := rowMean n (fun x => capped t (rho n x))

lemma layer_step {x u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : u ≤ v) :
    (v^2-u^2)*(if v < x then 1 else 0) ≤ capped v x - capped u x ∧
    capped v x - capped u x ≤ (v^2-u^2)*(if u < x then 1 else 0) := by
  have huv := pow_le_pow_left₀ hu hv 2
  unfold capped
  by_cases h : v < x
  · have hvx := pow_le_pow_left₀ (hu.trans hv) h.le 2
    rw [ite_eq_left h, ite_eq_left (hv.trans_lt h), min_eq_right hvx,
      min_eq_right (huv.trans hvx)]
    simp
  rw [ite_eq_right h, min_eq_left (pow_le_pow_left₀ hx (le_of_not_gt h) 2)]
  split
  · rename_i hh
    have e := pow_le_pow_left₀ hu hh.le 2
    rw [min_eq_right e]
    constructor <;> linarith [pow_le_pow_left₀ hx (le_of_not_gt h) 2]
  rename_i hh
  rw [min_eq_left (pow_le_pow_left₀ hx (le_of_not_gt hh) 2)]
  simp

lemma layer_mean (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (v^2-u^2)*exceed n v ≤ cappedMean n v - cappedMean n u ∧
    cappedMean n v - cappedMean n u ≤ (v^2-u^2)*exceed n u := by
  unfold exceed cappedMean
  rw [← mean_mul, ← mean_sub, ← mean_mul]
  exact ⟨mean_le _ fun i => (layer_step (rho_nonneg n i) hu hv).1,
    mean_le _ fun i => (layer_step (rho_nonneg n i) hu hv).2⟩

lemma layer_ratio (n : ℕ) {u a : ℝ} (hu : 0 ≤ u) (ha : 1 ≤ a) :
    (1-(a^2)⁻¹)*((a*u)^2*exceed n (a*u)) ≤ cappedMean n (a*u) - cappedMean n u ∧
    cappedMean n (a*u) - cappedMean n u ≤ (a^2-1)*(u^2*exceed n u) := by
  have h := layer_mean n hu (le_mul_of_one_le_left hu ha)
  have he := zero_lt_one.trans_le ha
  constructor
  · apply le_trans _ h.1
    apply le_of_eq
    field_simp
  linarith [h.2]

end
end Energy

/-! A bounded balance identity. Only the mixed term has to be estimated
at large heights. -/

namespace Energy
open Filter Topology Function
noncomputable section

lemma cap_dilate {a : ℝ} (_ha : 0 ≤ a) (t x : ℝ) :
    capped (a*t) (a*x) = a^2 * capped t x := by
  unfold capped
  rw [mul_pow, mul_pow, mul_min_of_nonneg _ _ (sq_nonneg a)]

lemma cap_lip {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |capped t x - capped t y| ≤ 2*t*|x-y| := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x ≤ y) :
      |capped t x - capped t y| ≤ 2*t*|x-y| := by
    have e := pow_le_pow_left₀ hx he 2
    unfold capped
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right _ e)),
      abs_of_nonpos (sub_nonpos.mpr he)]
    rcases le_total t x with a|a
    · rw [min_eq_right (pow_le_pow_left₀ ht a 2),
        min_eq_right (pow_le_pow_left₀ ht (a.trans he) 2)]
      nlinarith
    rw [min_eq_left (pow_le_pow_left₀ hx a 2)]
    rcases le_total t y with b|b
    · rw [min_eq_right (pow_le_pow_left₀ ht b 2)]
      nlinarith [sq_nonneg (x-t)]
    rw [min_eq_left (pow_le_pow_left₀ hy b 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*t-x-y by linarith)]
  rcases le_total x y with e|e
  · exact h _ _ hx hy e
  rw [abs_sub_comm, abs_sub_comm x y]
  exact h _ _ hy hx e

lemma adjacent_capped (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    |cappedMean (n+1) t - cappedMean n t| ≤ 2*t*oscill n := by
  have h : Level n (fun i => capped t (rho n i)) :=
    fun i => congrArg (capped t) (rho_periodic n i)
  rw [cappedMean, cappedMean, ← rowMean_succ h, ← mean_sub, oscill, ← mean_mul]
  exact (abs_mean _ _).trans (mean_le _ fun v =>
    cap_lip ht (rho_nonneg _ _) (rho_nonneg _ _))

/-- Difference between the true and capped mixed products. -/
def spill (t x y : ℝ) :=
  (6*x*y - capped (2*t) (3*x+y) + capped (2*t) (3*x) + capped (2*t) y) / 3

lemma spill_bounds {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ spill t x y ∧ spill t x y ≤ 3*(x*y) := by
  have a : (3*x)^2 ≤ (3*x+y)^2 := by nlinarith
  have b : y^2 ≤ (3*x+y)^2 := by nlinarith
  have c : min ((3*x)^2) ((2*t)^2) + min (y^2) ((2*t)^2) -
      min ((3*x+y)^2) ((2*t)^2) ≤ 3*(x*y) := by
    rcases le_total (3*x) y with h|h
    · nlinarith [min_le_min_right ((2*t)^2) b, min_le_left ((3*x)^2) ((2*t)^2)]
    nlinarith [min_le_min_right ((2*t)^2) a, min_le_left (y^2) ((2*t)^2)]
  unfold spill capped
  constructor
  · rcases le_total ((2*t)^2) ((3*x)^2) with e|e
    · rw [min_eq_right e, min_eq_right (e.trans a)]
      nlinarith [le_min (sq_nonneg y) (sq_nonneg (2*t))]
    rcases le_total ((2*t)^2) (y^2) with f|f
    · rw [min_eq_right f, min_eq_right (f.trans b), min_eq_left e]
      nlinarith
    rw [min_eq_left e, min_eq_left f]
    nlinarith [min_le_left ((3*x+y)^2) ((2*t)^2)]
  linarith

lemma spill_zero {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 3*x+y ≤ 2*t) :
    spill t x y = 0 := by
  unfold spill capped
  rw [min_eq_left (pow_le_pow_left₀ (by positivity) h 2),
    min_eq_left (pow_le_pow_left₀ (by positivity) (show 3*x ≤ 2*t by linarith) 2),
    min_eq_left (pow_le_pow_left₀ hy (show y ≤ 2*t by linarith) 2)]
  ring

def spillRow (n : ℕ) (t : ℝ) (i : ℕ) := spill t (rho n i) (rho (n+1) (3*i+1))

lemma spill_level (n : ℕ) (t : ℝ) : Level n (spillRow n t) := by
  intro v
  rw [spillRow, spillRow, rho_periodic, mul_add, ← pow_succ', add_right_comm, rho_periodic]

lemma capped_point (n v : ℕ) (t : ℝ) :
    4*capped t (rho (n+1) v) = capped (2*t) (rho (n+1) (2*v)) +
      9*branch (fun i => capped ((2/3)*t) (rho n i)) v +
      6*branch (pair n) v - 3*branch (spillRow n t) v := by
  have h : 2*rho (n+1) v = 3*branch (rho n) v + rho (n+1) (2*v) := by
    linarith [rho_eq n v]
  rw [show (4:ℝ) = 2^2 by norm_num, ← cap_dilate (by norm_num : (0:ℝ) ≤ 2), h]
  by_cases hv : v%3 = 2
  · simp only [branch, ite_eq_left hv, spillRow, pair, pre_eq hv, spill]
    have hh := cap_dilate (by norm_num : (0:ℝ) ≤ 3) ((2/3)*t) (rho n (pre v))
    rw [show (3:ℝ)*(2/3*t) = 2*t by ring] at hh
    linarith
  simp [branch,hv]

theorem capped_balance (n : ℕ) (t : ℝ) :
    4*cappedMean (n+1) t - cappedMean (n+1) (2*t) - 3*cappedMean n ((2/3)*t) =
      3*increment n - rowMean n (spillRow n t) := by
  have hp (m : ℕ) (s : ℝ) : Level m (fun i => capped s (rho m i)) :=
    fun i => congrArg (capped s) (rho_periodic m i)
  have e := congrArg (rowMean (n+1)) (funext (fun i => capped_point n i t))
  rw [mean_mul, mean_sub, mean_add, mean_add, mean_mul, mean_mul, mean_mul,
    mean_double (hp _ _), mean_branch (hp _ _), mean_branch (pair_level _),
    mean_branch (spill_level _ _)] at e
  rw [increment_pair]
  unfold cappedMean
  linarith

end
end Energy

/-! Uniform control of clipping at the two ends of one branch. -/

namespace Energy
open Filter Topology
noncomputable section

lemma spill_cut {x y t R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (hR : 1 ≤ R) (hd : 0 < δ) :
    spill t x y ≤ 3*(R/t)*(3*x+y) + 3*(1/R^δ)*(x*y)^(1+δ) := by
  have hr := zero_lt_one.trans_le hR
  by_cases he : 3*x+y ≤ 2*t
  · rw [spill_zero hx hy he]
    positivity
  apply (spill_bounds hx hy).2.trans
  rcases le_total R (x*y) with h|h
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc 3 (1/R^δ)]
    exact mul_le_mul_of_nonneg_left (power_cut (mul_nonneg hx hy) hR hd h) (by norm_num)
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply h.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  exact mul_le_mul_of_nonneg_left (by linarith) hr.le

lemma spill_estimate {t R δ B : ℝ} (ht : 0 < t) (hR : 1 ≤ R) (hd : 0 < δ) (n : ℕ)
    (hB : rowMean n (fun i => pair n i ^ (1+δ)) ≤ B) :
    rowMean n (spillRow n t) ≤ 18*R/t + 3*(1/R^δ)*B := by
  have hr := zero_lt_one.trans_le hR
  apply (mean_le n (fun i => spill_cut (rho_nonneg n i)
    (rho_nonneg (n+1) (3*i+1)) ht hR hd)).trans
  rw [mean_add, mean_mul, mean_add, mean_mul, mean_mul, mean_rho]
  apply add_le_add
  · have h := mean_odd _ n (rho_nonneg (n+1))
    rw [mean_rho] at h
    have hi := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3*(R/t))
    rw [mul_div_assoc]
    linarith
  exact mul_le_mul_of_nonneg_left hB (by positivity)

end
end Energy
