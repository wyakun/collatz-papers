module

public import Weights.Tube
public import Weights.Rulers

/-! The smaller gauge and the cost of the tube cover. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped ENNReal

def third (x : ℝ) := x^((1:ℝ)/3)
def little (a : ℝ) (r : ℝ≥0∞) :=
  ENNReal.ofReal (r.toReal^theta * exp (a * third (log (1/r.toReal))))

lemma third_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ third x := Real.rpow_nonneg hx _
lemma bitLog_nn (n : ℕ) : 0 ≤ bitLog n := mul_nonneg (Nat.cast_nonneg _) log2pos.le

lemma little_at (a : ℝ) (n : ℕ) : little a (sizeAt n) =
    ENNReal.ofReal (price theta ^ n * exp (a * third (bitLog n))) := by
  rw [little,sizeAt,ENNReal.toReal_ofReal (rad_pos n).le,rad_log,cost_at,price_pow,bitLog]
  ring_nf

lemma third_le {n m : ℕ} (h : n ≤ 12*m^3) :
    third (bitLog n) ≤ 3*(m:ℝ) := by
  have hh : (n:ℝ) ≤ 12*m^3 := by exact_mod_cast h
  have he : bitLog n ≤ (3*(m:ℝ))^3 := by
    rw [bitLog]
    nlinarith [log_two_lt_d9,pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]
  apply le_trans (Real.rpow_le_rpow (bitLog_nn n) he (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num

lemma tube_rate {a : ℝ} (ha : a ≤ 1/16) : 3*a+P*width ≤ log 2/2 := by
  have hh := mul_le_mul_of_nonneg_left width_le P_pos.le
  have hp : P ≤ 2 := by linarith [P_lt,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [log_two_gt_d9]

lemma confined_price {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/16) (m : ℕ)
    (w : Bits (lengthAt m)) (hw : confined m w) :
    price theta ^ lengthAt m * exp (a * third (bitLog (lengthAt m))) ≤
      exp (log 2/2*m)*wt Rates.slope w := by
  have hh := abs_le.mp (hw (lengthAt m) (by unfold lengthAt; omega) le_rfl)
  have he := third_le (n := lengthAt m) (m := m) (by unfold lengthAt; omega)
  rw [tilt_bit,mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (price_nn _ _)
  exact exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left he ha,
      mul_le_mul_of_nonneg_right (tube_rate hu) (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hh.1 P_pos.le])

def trapped (m : ℕ) : Finset (Bits (lengthAt m)) := univ.filter (confined m)

lemma tube_payment {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/16) {m : ℕ} (hm : 1 ≤ width*m) :
    ∑ _w ∈ trapped m, little a (sizeAt (lengthAt m)) ≤
      ENNReal.ofReal (exp (-(log 2/2)) ^ m) := by
  simp_rw [little_at]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    mul_nonneg (price_nn _ _) (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  apply (sum_le_sum (s := trapped m) fun w hw => confined_price ha hu m w
    (mem_filter.mp hw).2).trans
  rw [← mul_sum,trapped,sum_filter,← prob_sum]
  apply (mul_le_mul_of_nonneg_left (confined_bound hm) (exp_pos _).le).trans_eq
  rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num),one_div],
    ← exp_nat_mul,← exp_nat_mul,← exp_add]
  congr 1
  ring

def confinedOften := {x : Two | ∀ N : ℕ, ∃ m ≥ N, ∃ w ∈ trapped m, x ∈ patch w}

lemma width_large : ∀ᶠ m : ℕ in atTop, 1 ≤ width*m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop width_pos).eventually (eventually_ge_atTop _)

theorem confined_null {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/16) :
    Measure.mkMetric (little a) confinedOften = 0 := by
  apply null_patches (α := fun m => Bits (lengthAt m)) (little a) _
    (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by linarith [log2pos] : -(log 2/2) < 0)))
    trapped (fun m _ => lengthAt m) (fun m w => w)
  · filter_upwards [eventually_ge_atTop 1] with m hm _ _
    have h : m ≤ m^3 := by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 3)
    unfold lengthAt; omega
  · exact width_large.mono fun _ hm => tube_payment ha hu hm
  exact fun _ hx => hx

end
end Collatz.Weights
