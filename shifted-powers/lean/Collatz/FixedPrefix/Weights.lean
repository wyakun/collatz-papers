module

public import Collatz.FixedPrefix.Limit

/-!
# Exact change of measure for the free suffix
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {n m t h L : ℕ}

def price (n m : ℕ) := (2*slope)^m / B slope^(n-m)

lemma price_pos (n m : ℕ) : 0 < price n m :=
  div_pos (pow_pos (zero_lt_one.trans tilt_slope.twice) _) (pow_pos tilt_slope.bpos _)

lemma price_eq (hm : m ≤ n) : price n m = (Z slope ^ m)⁻¹ / B slope ^ n := by
  have hb := tilt_slope.bpos
  have hz := tilt_slope.odds.1
  have he := congrArg (fun x : ℝ => x^m) (tilt_cancel tilt_slope)
  rw [mul_pow,mul_pow,one_pow] at he
  rw [price,show B slope ^ n = B slope ^ m * B slope ^ (n-m) by
    rw [← pow_add,Nat.add_sub_of_le hm]]
  field_simp
  linarith only [he]

lemma all_ones (n : ℕ) : price n n = (2*slope)^n := by simp [price]

lemma tilted_fair (hm : m ≤ n) (ht : n ≤ t) (w : Bits (t-n))
    (he : m+count w = bar t+h) :
    time t * (1/2^(t-n)) =
      price n m * Z slope ^ ((h:ℝ)+phase t) * wt slope w := by
  have hf : m+(n-m)+(t-n) = t := by omega
  have hword := tilt_factor tilt_slope hf w he
  rw [price,odds_power,← phase_exact]
  have hb := tilt_slope.bpos
  rw [show (1:ℝ)/2^(t-n) =
    (scale slope t * Z slope ^ h * (2*slope)^m * wt slope w)/B slope^(n-m) from
      (eq_div_iff (pow_pos hb _).ne').mpr (by rw [mul_comm]; exact hword.symm)]
  ring

def scaled (c : Condition) (n m t h : ℕ) :=
  Real.sqrt t ^ power c * (time t * fair (L := t-n) (cell c n m t h))

def target (c : Condition) (n m t h : ℕ) :=
  price n m * Z slope ^ ((h:ℝ)+phase t) * lead c n m t h

theorem rescale (c : Condition) (hm : m ≤ n) (ht : n ≤ t) (h : ℕ) :
    scaled c n m t h = price n m * Z slope ^ ((h:ℝ)+phase t) *
      (Real.sqrt t ^ power c * tilted c n m t h) := by
  rw [scaled,fair,tilted,prob_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hw : cell c n m t h w
  · rw [ite_eq_left hw,ite_eq_left hw,tilted_fair hm ht w hw.1]
    ring
  simp [hw]

lemma geom_bound (n m t h : ℕ) :
    |price n m * Z slope ^ ((h:ℝ)+phase t)| ≤ price n m * Z slope ^ h := by
  have hp := price_pos n m
  have hz := tilt_slope.odds.1
  rw [abs_of_pos (by positivity),odds_power,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (phase_bounds t).2

theorem limit_cell (c : Condition) (hm : m ≤ n) (h : ℕ) :
    Tendsto (fun t => scaled c n m t h - target c n m t h) atTop (𝓝 0) := by
  apply (mul_bounded (scaled_cell c n m h)
    (Eventually.of_forall fun t => geom_bound n m t h)).congr'
  filter_upwards [eventually_ge_atTop n] with t ht
  dsimp only [target]
  rw [rescale c hm ht]
  ring

end

end Collatz.FixedPrefix
