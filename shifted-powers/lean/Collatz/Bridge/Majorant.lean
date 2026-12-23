module

public import Collatz.Bridge.Local
public import Collatz.Bridge.Split
public import Collatz.Rates.Ballot
public import Mathlib.Analysis.PSeries

/-!
# Two orientations of the ballot bound

In the negative case, read the segment before the minimum in
its original order, starting at height x and ending at zero.
-/

@[expose] public section

namespace Collatz.Bridge

open Rates Finset Classical

noncomputable section

def decay (j : ℕ) := 1 / rt j ^ 3

lemma decay_pos (j : ℕ) : 0 < decay j := one_div_pos.mpr (pow_pos (rt_pos _) _)

lemma decay_sum : Summable decay := by
  have h := (Real.summable_one_div_nat_rpow (p := 3/2)).mpr (by norm_num)
  have he := (summable_nat_add_iff 1).mpr h
  apply he.congr
  intro n
  unfold decay rt
  rw [Nat.cast_add,Nat.cast_one,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

def ballotCost (q A : ℝ) := 72 * (A+1) / varBit q ^ 3

lemma cost_pos {q A : ℝ} (hq : Bias q) (ha : 0 ≤ A) : 0 < ballotCost q A := by
  have hv := varBit_pos hq
  unfold ballotCost
  positivity

namespace Line

variable {D : Line} {A x : ℝ} {n : ℕ}

lemma Q_nonneg (hD : D.Regular) (n : ℕ) (x : ℝ) : 0 ≤ D.Q D.q n x :=
  law_nonneg hD.1 _ _

lemma Q_pos_bound (hq : Bias D.q) (he : D.e = 1) (hx : 0 ≤ x) (n : ℕ) :
    D.Q D.q n x * (rt n)^3 ≤ ballotCost D.q x := by
  rw [Q,law_prob]
  have hb := ballot hq (a := 0) le_rfl hx n
  apply le_trans _ (hb.trans_eq (by simp [ballotCost]))
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (rt_pos _).le _)
  apply prob_mono hq
  intro w hw
  constructor
  · intro i hi
    rw [zero_add,← he,← rise_take D w _ hi]
    have hs : D.Up (List.ofFn w) := hw.1
    rw [← List.take_append_drop i (List.ofFn w)] at hs
    exact hs.left.nonneg
  · rw [zero_add,← he,← rise_ofFn D]
    exact hw.2

lemma Q_neg_bound (hq : Bias D.q) (he : D.e = 1) (hx : 0 ≤ x) (n : ℕ) :
    D.flip.Q D.q n x * (rt n)^3 ≤ ballotCost D.q x := by
  rw [Q_flip,law_prob]
  have hb := ballot hq hx (b := 0) le_rfl n
  apply le_trans _ (hb.trans_eq (by simp [ballotCost]))
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (rt_pos _).le _)
  apply prob_mono hq
  intro w hw
  constructor
  · intro i hi
    rw [← he,← rise_take D w _ hi]
    linarith [hw.1.le (List.take_append_drop i (List.ofFn w)).symm,hw.2]
  · rw [← he,← rise_ofFn D]
    linarith [hw.2]

lemma Q_upper (hD : D.Regular) (hx : 0 ≤ x) (ha : x ≤ A) (n : ℕ) :
    D.Q D.q n x ≤ ballotCost D.q A * decay n := by
  have hb : D.Q D.q n x * (rt n)^3 ≤ ballotCost D.q x := by
    rcases hD.2 with h|h
    · exact Q_pos_bound hD.1 h hx n
    have he : D.flip.e = 1 := by simp [flip,h]
    have hh := Q_neg_bound (D := D.flip) hD.1 he hx n
    rwa [flip_twice] at hh
  rw [decay,← div_eq_mul_one_div, le_div_iff₀ (pow_pos (rt_pos n) _)]
  apply hb.trans
  unfold ballotCost
  exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (varBit_pos hD.1).le _)

lemma Q_empty (D : Line) (p : ℝ) {x : ℝ} (hn : 0 < n) (hx : x ≤ 0) :
    D.Q p n x = 0 := by
  rw [Q,law]
  apply sum_eq_zero
  intro w hw
  simp only [mem_filter,mem_bag] at hw
  have h := hw.2.1.pos (List.length_pos_iff.mp (by omega))
  exact (not_lt.mpr hx (h.trans_eq hw.2.2)).elim

end Line

end

end Collatz.Bridge
