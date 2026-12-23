module

public import Collatz.Rates.Words

/-!
# Integration by parts on the binary cube

The identity for arbitrary functions gives the variance, the fourth moment
and a point-mass formula. All sums are finite.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {m n : ℕ} {q : ℝ}

/-- The variance of one bit. -/
noncomputable def varBit (q : ℝ) := q * (1-q)

lemma varBit_pos (hq : Bias q) : 0 < varBit q := mul_pos hq.1 hq.compl.1

lemma varBit_le (hq : Bias q) : varBit q ≤ 1 := by
  unfold varBit
  nlinarith [hq.1,hq.2]

noncomputable def dev (q : ℝ) (w : Bits n) := (count w:ℝ) - n*q

lemma dev_step (q : ℝ) (b : Bool) (w : Bits n) :
    dev q (startBit b w) = dev q w + (b.toNat-q) := by
  unfold dev
  rw [count_step]
  push_cast
  ring

/-- Discrete integration by parts for a binomial sum. -/
lemma stein (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    E q (fun w : Bits (n+1) => dev q w * f (count w)) =
      (n+1:ℝ) * varBit q * E q (fun w : Bits n => f (count w+1) - f (count w)) := by
  induction n generalizing f with
  | zero =>
    rw [E_step]
    simp [dev,E,wt,count,ones_startBit,varBit]
    ring
  | succ n ih =>
    rw [E_step,E_step q (fun w : Bits (n+1) => f (count w+1) - f (count w))]
    simp only [dev_step,count_step,Bool.toNat_true,Bool.toNat_false,zero_add,Nat.add_comm 1,
      Nat.cast_one,Nat.cast_zero,add_mul,E_add,E_mul]
    rw [ih (fun i => f (i+1)),ih f]
    rw [E_step q (fun w : Bits (n+1) => f (count w+1)),
      E_step q (fun w : Bits (n+1) => f (count w))]
    simp only [count_step,Bool.toNat_true,Bool.toNat_false,zero_add,Nat.add_comm 1,E_sub,varBit]
    push_cast
    ring

lemma centered (q : ℝ) (n : ℕ) : E q (fun w : Bits n => dev q w) = 0 := by
  cases n with
  | zero => simp [dev,count]
  | succ n => simpa using stein q n (fun _ => 1)

lemma mean (q : ℝ) (n : ℕ) : E q (fun w : Bits n => (count w:ℝ)) = n*q := by
  have h := centered q n
  simp only [dev,E_sub,E_const,sub_eq_zero] at h
  exact h

theorem variance (q : ℝ) (n : ℕ) :
    E q (fun w : Bits n => dev q w ^ 2) = n * varBit q := by
  cases n with
  | zero => simp [dev,count]
  | succ n =>
    have h := stein q n (fun i => (i:ℝ) - (n+1:ℕ)*q)
    have he (w : Bits n) :
        ((count w+1:ℕ):ℝ) - (n+1:ℕ)*q - ((count w:ℝ) - (n+1:ℕ)*q) = 1 := by
      push_cast
      ring
    simp only [he,E_const,mul_one] at h
    simpa only [dev,sq,Nat.cast_add,Nat.cast_one] using h

theorem fourth (q : ℝ) (n : ℕ) :
    E q (fun w : Bits (n+1) => dev q w ^ 4) =
      (n+1:ℝ) * varBit q * (3*(n*varBit q) + (3*q^2-3*q+1)) := by
  have h := stein q n (fun i => ((i:ℝ) - (n+1:ℕ)*q)^3)
  have he (w : Bits n) :
      (((count w+1:ℕ):ℝ) - (n+1:ℕ)*q)^3 - ((count w:ℝ) - (n+1:ℕ)*q)^3 =
      3*(dev q w)^2 + (3-6*q)*dev q w + (3*q^2-3*q+1) := by
    unfold dev
    push_cast
    ring
  simp only [he,E_add,E_mul,E_const,centered,variance,mul_zero,add_zero] at h
  simpa only [dev,pow_succ' _ 3] using h

lemma fourth_le (hq : Bias q) (n : ℕ) :
    E q (fun w : Bits n => dev q w ^ 4) ≤ 3*(n:ℝ)^2 * varBit q := by
  cases n with
  | zero => simp [dev,count]
  | succ n =>
    rw [fourth,Nat.cast_succ]
    have hv := varBit_pos hq
    have h0 : 3*((n:ℝ)*varBit q) + (3*q^2-3*q+1) ≤ 3*((n:ℝ)+1) := by
      have h := mul_le_mul_of_nonneg_left (varBit_le hq) (Nat.cast_nonneg (α := ℝ) n)
      unfold varBit at hv
      linarith
    exact (mul_le_mul_of_nonneg_left h0 (show 0 ≤ (n+1:ℝ)*varBit q by positivity)).trans_eq
      (by ring)

theorem mean_abs_upper (hq : Bias q) (n : ℕ) :
    E q (fun w : Bits n => |dev q w|) ≤ Real.sqrt n := by
  by_cases hn : n = 0
  · simp [hn,dev,count]
  have hs : 0 < Real.sqrt n := by positivity
  have hh (w : Bits n) : (2*Real.sqrt n)*|dev q w| ≤ dev q w^2 + (n:ℝ) := by
    nlinarith [sq_nonneg (|dev q w|-Real.sqrt n),sq_abs (dev q w),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have h := E_mono hq hh
  rw [E_mul,E_add,E_const,variance] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt n by positivity)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (varBit_le hq) (Nat.cast_nonneg (α := ℝ) n)]

private lemma moment_ineq {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    4*r^2*x^2 ≤ 8*r^3*|x| + x^4 := by
  rcases le_total |x| (2*r) with h|h
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*r^2*|x| by positivity)
    rw [← sq_abs x]
    nlinarith only [hh,pow_nonneg (sq_nonneg x) 2,show x^4 = (x^2)^2 by ring]
  have hh : 4*r^2 ≤ x^2 := by nlinarith [sq_abs x]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x),
    show 0 ≤ 8*r^3*|x| by positivity]

theorem mean_abs_lower (hq : Bias q) (n : ℕ) :
    varBit q * Real.sqrt n ≤ 8 * E q (fun w : Bits n => |dev q w|) := by
  by_cases hn : n = 0
  · simp [hn,dev,count]
  have hs : 0 < Real.sqrt n := by positivity
  have h := E_mono hq (fun w : Bits n => moment_ineq hs.le (dev q w))
  rw [E_mul,variance,E_add,E_mul,Real.sq_sqrt (by positivity)] at h
  apply le_of_mul_le_mul_left _ (pow_pos hs 3)
  have h4 : Real.sqrt n ^ 3 * (varBit q * Real.sqrt n) = (n:ℝ)^2 * varBit q := by
    calc
      _ = (Real.sqrt n ^ 2)^2 * varBit q := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [h4]
  linarith only [h,fourth_le hq n]

end Collatz.Rates
