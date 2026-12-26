module

public import Records.GapSurvival

/-! Log gain and normalized intercept of a prescribed gap word. The sum stops before the last odd time. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

def logGain (F : Schedule) (i : ℕ) := (i:ℝ)*log 3-F.E i*log 2

lemma exp_gain (F : Schedule) (i : ℕ) :
    exp (logGain F i) = 3^i/(2:ℝ)^F.E i := by
  rw [logGain, exp_sub, ← log_pow, ← log_pow, exp_log (by positivity), exp_log (by positivity)]

lemma exp_neg_gain (F : Schedule) (i : ℕ) :
    exp (-logGain F i) = 2^F.E i/(3:ℝ)^i := by
  rw [exp_neg,exp_gain,inv_div]

theorem normalized_sum (F : Schedule) (n : ℕ) :
    (F.B n:ℝ)/(3:ℝ)^n = (1/3)*∑ i ∈ range n, exp (-logGain F i) := by
  induction n with
  | zero => simp [Schedule.B]
  | succ n ih =>
    rw [Schedule.B_succ,sum_range_succ,mul_add,← ih,exp_neg_gain,pow_succ]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N,Nat.cast_pow]
    field_simp

theorem intercept_formula (F : Schedule) (n : ℕ) :
    heightAt F n = exp (logGain F n) * (1/3*∑ i ∈ range n, exp (-logGain F i)) := by
  rw [← normalized_sum,exp_gain,heightAt]
  field_simp

end Gaps

end
end Collatz.B2
