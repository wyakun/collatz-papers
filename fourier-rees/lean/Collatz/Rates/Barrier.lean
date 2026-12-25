module

public import Collatz.Rates.Atoms

/-!
# A one-sided estimate by finite induction

A linear term and a quadratic potential dominate the survival recursion
for either sign. The argument uses no stopping-time limit.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {n i : ℕ} {q e R a : ℝ}

/-- Signed height above the line of slope q, with sign e. -/
noncomputable def height (q e : ℝ) (w : Bits n) (i : ℕ) :=
  e * ((ones w i:ℝ) - i*q)

def Above (q e a : ℝ) (w : Bits n) : Prop :=
  ∀ i, i ≤ n → 0 ≤ a + height q e w i

noncomputable def stay (q e a : ℝ) (n : ℕ) :=
  prob q (fun w : Bits n => Above q e a w)

@[simp] lemma height_zero (q e : ℝ) (w : Bits n) : height q e w 0 = 0 := by
  simp [height]

lemma above_nonneg {w : Bits n} (h : Above q e a w) : 0 ≤ a := by
  simpa using h 0 (Nat.zero_le _)

lemma height_step (b : Bool) (w : Bits n) (hi : i ≤ n) :
    height q e (startBit b w) (i+1) =
      e*(b.toNat-q) + height q e w i := by
  unfold height
  rw [ones_startBit b w hi]
  push_cast
  ring

lemma above_step (ha : 0 ≤ a) (b : Bool) (w : Bits n) :
    Above q e a (startBit b w) ↔ Above q e (a+e*(b.toNat-q)) w := by
  constructor
  · intro h i hi
    have hh := h (i+1) (by omega)
    rwa [height_step b w hi,← add_assoc] at hh
  intro h i hi
  cases i with
  | zero => simpa using ha
  | succ i =>
    rw [height_step b w (by omega),← add_assoc]
    exact h i (by omega)

lemma stay_step (q e : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    stay q e a (n+1) =
      q * stay q e (a+e*(1-q)) n + (1-q) * stay q e (a+e*(0-q)) n := by
  unfold stay
  rw [prob_step]
  simp only [above_step ha,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero]

lemma stay_le_one (hq : Bias q) (e a : ℝ) (n : ℕ) :
    stay q e a n ≤ 1 := prob_le_one hq _

lemma stay_neg (q e : ℝ) (ha : a < 0) (n : ℕ) : stay q e a n = 0 :=
  prob_empty q fun _ h => (not_le.mpr ha) (above_nonneg h)

private noncomputable def cap (q R : ℝ) (n : ℕ) (a : ℝ) :=
  (n+1:ℝ)*(a+1)*varBit q + (a+1)*(R+1-a)*R

private lemma cap_step (q R a : ℝ) (n : ℕ) (he : e^2 = 1) :
    q * cap q R n (a+e*(1-q)) + (1-q) * cap q R n (a+e*(0-q)) =
      cap q R n a - R*varBit q := by
  calc
    _ = cap q R n a - R*varBit q*e^2 := by unfold cap varBit; ring
    _ = _ := by rw [he,mul_one]

private lemma cap_nonneg (hq : Bias q) (hR : 1 ≤ R)
    (hl : -1 ≤ a) (hu : a ≤ R+1) (n : ℕ) : 0 ≤ cap q R n a := by
  have hv := varBit_pos hq
  have h1 : 0 ≤ a+1 := by linarith
  have h2 : 0 ≤ R+1-a := by linarith
  unfold cap
  positivity

private lemma stay_cap (hq : Bias q) (he : e^2 = 1) (hR : 1 ≤ R)
    (n : ℕ) (hl : -1 ≤ a) (hu : a ≤ R+1) :
    ((n:ℝ)+1)*R*varBit q * stay q e a n ≤ cap q R n a := by
  have hv := varBit_pos hq
  have hRp : 0 < R := by linarith
  induction n generalizing a
  all_goals
    by_cases ha : a < 0
    · rw [stay_neg q e ha,mul_zero]
      exact cap_nonneg hq hR hl hu _
    have hp : 0 ≤ a := le_of_not_gt ha
    have h1 : 1 ≤ a+1 := by linarith
    have hu' : 0 ≤ R+1-a := by linarith
    by_cases h : R ≤ a+1
    · refine (mul_le_mul_of_nonneg_left (stay_le_one hq e a _) (by positivity)).trans ?_
      rw [mul_one,cap]
      exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · have hh : R*varBit q ≤ (a+1)*(R+1-a)*R := by
      have h2 : 1 ≤ R+1-a := by linarith
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_right ((varBit_le hq).trans (one_le_mul_of_one_le_of_one_le h1 h2))
        hRp.le
    simp only [Nat.cast_zero,zero_add,one_mul,cap]
    exact (mul_le_of_le_one_right (by positivity) (stay_le_one hq _ _ _)).trans
      (le_add_of_nonneg_of_le (by positivity) hh)
  · rename_i n ih
    have he' : e = 1 ∨ e = -1 := by
      have h0 : (e-1)*(e+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h0 with h0|h0 <;> [left; right] <;> linarith
    have hq1 := hq.1
    have hq2 := hq.2
    have ih1 := ih (a := a+e*(1-q)) (by rcases he' with he'|he' <;> subst e <;> linarith)
      (by rcases he' with he'|he' <;> subst e <;> linarith)
    have ih0 := ih (a := a+e*(0-q)) (by rcases he' with he'|he' <;> subst e <;> linarith)
      (by rcases he' with he'|he' <;> subst e <;> linarith)
    have hx := add_le_add (mul_le_mul_of_nonneg_left ih1 hq.1.le)
      (mul_le_mul_of_nonneg_left ih0 hq.compl.1.le)
    rw [cap_step q R a n he] at hx
    have hnext : cap q R (n+1) a = cap q R n a + (a+1)*varBit q := by
      unfold cap
      push_cast
      ring
    have hb := mul_le_mul_of_nonneg_left (stay_le_one hq e a (n+1)) (mul_pos hRp hv).le
    rw [hnext,Nat.cast_succ,stay_step _ _ hp]
    rw [stay_step _ _ hp] at hb
    linarith only [hx,hb,show 0 ≤ (a+1)*varBit q by positivity]

theorem stay_upper (hq : Bias q) (he : e^2 = 1) (ha : 0 ≤ a) (n : ℕ) :
    stay q e a n * rt n ≤ 3*(a+1)/varBit q := by
  have hv := varBit_pos hq
  have hr := rt_pos n
  have hr1 := one_le_rt n
  rw [le_div_iff₀ hv]
  by_cases h : rt n + 1 < a
  · have h1 := mul_le_mul_of_nonneg_right (stay_le_one hq e a n) hr.le
    have h2 := mul_le_mul_of_nonneg_left (varBit_le hq) hr.le
    nlinarith only [h,hr,mul_le_mul_of_nonneg_right h1 hv.le,h2]
  have hh := stay_cap hq he hr1 n (a := a) (by linarith) (le_of_not_gt h)
  rw [cap,← rt_sq] at hh
  have h1 := mul_le_mul_of_nonneg_left (varBit_le hq)
    (show 0 ≤ rt n^2*(a+1) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (show rt n + 1 - a ≤ 2*rt n by linarith)
    (show 0 ≤ (a+1) * rt n by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  linarith only [hh,h1,h2]

end Collatz.Rates
