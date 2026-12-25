module

public import Collatz.Rates.Moments

/-!
# Local estimates without a limit theorem

Testing the discrete integration formula against an upper tail relates
one atom at time n to an absolute moment at time n+1.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {q C : ℝ} {n k : ℕ}

noncomputable def atom (q : ℝ) (n k : ℕ) := prob q (fun w : Bits n => count w = k)

noncomputable def rt (n : ℕ) := Real.sqrt ((n:ℝ)+1)

lemma rt_sq (n : ℕ) : rt n ^ 2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)

lemma one_le_rt (n : ℕ) : 1 ≤ rt n := by
  have h : 0 ≤ rt n := Real.sqrt_nonneg _
  nlinarith [rt_sq n, Nat.cast_nonneg (α := ℝ) n]

lemma rt_pos (n : ℕ) : 0 < rt n := lt_of_lt_of_le zero_lt_one (one_le_rt n)

lemma rt_mono {m n : ℕ} (h : m ≤ n) : rt m ≤ rt n := by
  apply Real.sqrt_le_sqrt
  gcongr

lemma atom_nonneg (hq : Bias q) (n k : ℕ) : 0 ≤ atom q n k := prob_nonneg hq _

theorem atom_formula (q : ℝ) (n k : ℕ) :
    (n+1:ℝ) * varBit q * atom q n k =
      E q (fun w : Bits (n+1) => dev q w * if k < count w then 1 else 0) := by
  rw [stein q n (fun i => if k < i then 1 else 0)]
  unfold atom prob
  congr 1
  apply E_congr
  intro w
  rcases lt_trichotomy k (count w) with h | h | h
  · simp [h,h.ne',show k < count w+1 by omega]
  · simp [h]
  · simp [h.ne,not_lt.mpr h.le,show ¬k < count w+1 by omega]

theorem atom_upper (hq : Bias q) (n k : ℕ) :
    atom q n k * rt n ≤ 1 / varBit q := by
  have h := calc
    _ = _ := atom_formula q n k
    _ ≤ E q (fun w : Bits (n+1) => |dev q w|) := by
      apply E_mono hq
      intro w
      split <;> simp [le_abs_self]
    _ ≤ Real.sqrt (n+1:ℕ) := mean_abs_upper hq _
  rw [Nat.cast_succ] at h
  change _ ≤ rt n at h
  rw [le_div_iff₀ (varBit_pos hq)]
  apply le_of_mul_le_mul_left _ (rt_pos n)
  calc
    _ = (rt n)^2 * varBit q * atom q n k := by ring
    _ ≤ _ := by rw [rt_sq, mul_one]; exact h

private lemma threshold_ineq {x y C : ℝ} (h : |y| ≤ C) :
    |x| ≤ 2*(x * if y < x then (1:ℝ) else 0) - x + 2*C := by
  rw [abs_le] at h ⊢
  split <;> constructor <;> linarith

theorem atom_lower (hq : Bias q) (hC : |(k:ℝ) - ((n:ℝ)+1)*q| ≤ C)
    (hn : 32*C ≤ varBit q * rt n) : 1 ≤ 32 * (atom q n k * rt n) := by
  have ht (w : Bits (n+1)) :
      |dev q w| ≤ 2*(dev q w * if k < count w then (1:ℝ) else 0) - dev q w + 2*C := by
    have hh := threshold_ineq (x := dev q w) hC
    have he : (k:ℝ) - ((n:ℝ)+1)*q < dev q w ↔ k < count w := by
      simp [dev]
    simpa only [he] using hh
  have h := E_mono hq ht
  rw [E_add,E_const,E_sub,E_mul,centered,← atom_formula] at h
  have ha := mean_abs_lower hq (n+1)
  rw [Nat.cast_succ] at ha
  change varBit q * rt n ≤ _ at ha
  apply le_of_mul_le_mul_left _ (mul_pos (varBit_pos hq) (rt_pos n))
  have he : (varBit q * rt n) * (32 * (atom q n k * rt n)) =
      32 * (((n:ℝ)+1) * varBit q * atom q n k) := by
    rw [← rt_sq]
    ring
  rw [he]
  linarith only [h,ha,hn]

end Collatz.Rates
