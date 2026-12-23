module

public import Collatz.SquareProfile.Profiles

/-!
# The two explicit asymptotic totals
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

def leftWeight (c : Condition) (k : ℕ) :=
  match c with
  | high => rho 2 slope ^ k
  | safe => rho 2 slope ^ k * standard.flip.U (launch 2 k)

def rightWeight (c : Condition) (t h : ℕ) :=
  match c with
  | high => Z slope ^ ((h:ℝ)+phase t)
  | safe => Z slope ^ ((h:ℝ)+phase t) * standard.U (h+phase t)

lemma prediction_product (c : Condition) (t k h : ℕ) :
    prediction c t (k,h) = D₂ * leftWeight c k * rightWeight c t h := by
  cases c <;> simp only [leftWeight,rightWeight,high_prediction,safe_prediction,mul_assoc]

lemma prediction_total (c : Condition) (t : ℕ) :
    ∑' z, prediction c t z =
      D₂ * (∑' k, leftWeight c k) * ∑' h, rightWeight c t h := by
  rw [(prediction_sum c t).tsum_prod]
  simp_rw [prediction_product,tsum_mul_left,tsum_mul_right,tsum_mul_left]

lemma left_nonneg (c : Condition) (k : ℕ) : 0 ≤ leftWeight c k := by
  cases c with
  | high => exact pow_nonneg geometric_square.1.le _
  | safe =>
    exact mul_nonneg (pow_nonneg geometric_square.1.le _) (U_nonneg regular_standard.flip _)

lemma left_sum (c : Condition) : Summable (leftWeight c) := by
  cases c with
  | high => exact summable_geometric_of_lt_one geometric_square.1.le geometric_square.2
  | safe =>
    obtain ⟨A,_,ha⟩ := renewal_growth regular_standard.flip
    apply ((geometric_quadratic geometric_square).mul_left A).of_nonneg_of_le (left_nonneg _)
    intro k
    have hu : launch 2 k ≤ 2*k+1 := (launch_le 2 k).trans (by push_cast; linarith)
    exact (mul_le_mul_of_nonneg_left (ha _ _ hu)
      (pow_nonneg geometric_square.1.le k)).trans_eq (by ring)

def A₂ := ∑' k, leftWeight safe k

lemma left_support (k : ℕ) : 0 < leftWeight safe k ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra hn
    have hx := not_lt.mp (mt (launch_pos k).mp hn)
    rw [leftWeight,U_zero _ hx,mul_zero] at h
    exact (lt_irrefl _ h)
  intro hk
  exact mul_pos (pow_pos geometric_square.1 _) (zero_lt_one.trans_le
    (U_lower regular_standard.flip ((launch_pos _).mpr hk)))

theorem A₂_formula :
    A₂ = ∑' k : ℕ, rho 2 slope ^ (k+3) * standard.flip.U (launch 2 (k+3)) := by
  have h : ∑ k ∈ range 3, leftWeight safe k = 0 := by
    apply sum_eq_zero
    intro k hk
    exact le_antisymm (not_lt.mp (mt (left_support k).mp (not_le.mpr (mem_range.mp hk))))
      (left_nonneg _ _)
  rw [A₂,← (left_sum safe).sum_add_tsum_nat_add 3,h,zero_add]
  rfl

lemma A₂_pos : 0 < A₂ :=
  ((left_support 3).mpr le_rfl).trans_le ((left_sum safe).le_tsum 3 (fun j _ => left_nonneg _ j))

lemma high_total (t : ℕ) :
    ∑' z, prediction high t z =
      D₂ * Z slope ^ phase t / ((1-rho 2 slope)*(1-Z slope)) := by
  rw [prediction_total]
  simp only [leftWeight,rightWeight,odds_power,tsum_mul_right,
    tsum_geometric_of_lt_one geometric_square.1.le geometric_square.2,
    tsum_geometric_of_lt_one tilt_slope.odds.1.le tilt_slope.odds.2]
  rw [div_eq_mul_inv,mul_inv]
  ring

lemma safe_total (t : ℕ) :
    ∑' z, prediction safe t z =
      D₂ * A₂ * ∑' h : ℕ, Z slope ^ ((h:ℝ)+phase t) * standard.U (h+phase t) :=
  prediction_total safe t

lemma observed_total (c : Condition) (ht : 0 < t) :
    ∑' z, observed c t z = Real.sqrt t ^ power c *
      (time t * probability 2 t (event c)) := by
  have hp : ∀ w : Bits t, event c w → High w := by
    cases c with
    | high => exact fun _ h => h
    | safe => exact fun _ h => Safe.high h ht
  simp only [observed,tsum_mul_left,joint_total hp]

theorem endpoint_total :
    Tendsto (fun t : ℕ => Real.sqrt t * (time t * endpoint 2 t) -
      D₂ * Z slope ^ phase t / ((1-rho 2 slope)*(1-Z slope))) atTop (𝓝 0) := by
  apply (total_limit high).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [observed_total high ht,high_total,endpoint_as le_rfl ht,power,pow_one,event]

theorem survival_total :
    Tendsto (fun t : ℕ => Real.sqrt t ^ 3 * (time t * survival 2 t) -
      D₂ * A₂ * ∑' h : ℕ, Z slope ^ ((h:ℝ)+phase t) * standard.U (h+phase t))
      atTop (𝓝 0) := by
  apply (total_limit safe).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [observed_total safe ht,safe_total,survival_as le_rfl ht,power,event]

end

end Collatz.SquareProfile
