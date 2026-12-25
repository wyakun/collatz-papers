module

public import Collatz.Powers.Probability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# Finite Bernoulli words

Expectations are finite sums. The parameter condition is needed only for
positivity and inequalities.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

noncomputable section

def Bias (q : ℝ) : Prop := 0 < q ∧ q < 1

variable {n m i : ℕ} {q : ℝ}

lemma Bias.compl (hq : Bias q) : Bias (1-q) := ⟨by linarith [hq.2], by linarith [hq.1]⟩

@[simp] lemma ones_zero (w : Bits n) : ones w 0 = 0 := by simp [ones]

lemma ones_le (w : Bits n) (hi : i ≤ n) : ones w i ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ones_succ _ hi]
    exact Nat.add_le_add (ih (by omega)) (by cases w ⟨i,hi⟩ <;> decide)

def count (w : Bits n) := ones w n

lemma count_le (w : Bits n) : count w ≤ n := ones_le w le_rfl

lemma count_step (b : Bool) (w : Bits n) :
    count (startBit b w) = b.toNat + count w := ones_startBit b w le_rfl

def wt (q : ℝ) (w : Bits n) := q ^ count w * (1-q) ^ (n-count w)

def E (q : ℝ) (f : Bits n → ℝ) := ∑ w, wt q w * f w

def prob (q : ℝ) (P : Bits n → Prop) := E q (fun w => if P w then 1 else 0)

lemma prob_sum (q : ℝ) (P : Bits n → Prop) :
    prob q P = ∑ w, if P w then wt q w else 0 := by simp [prob,E,mul_ite]

lemma wt_pos (hq : Bias q) (w : Bits n) : 0 < wt q w :=
  mul_pos (pow_pos hq.1 _) (pow_pos hq.compl.1 _)

lemma wt_step (q : ℝ) (b : Bool) (w : Bits n) :
    wt q (startBit b w) = (if b then q else 1-q) * wt q w := by
  unfold wt
  rw [count_step]
  have h := count_le w
  cases b
  · simp only [Bool.toNat_false,zero_add,Bool.false_eq_true,ite_false,
      show n+1-count w = n-count w+1 by omega,pow_succ]
    ring
  · simp only [Bool.toNat_true,ite_true,show n+1-(1+count w) = n-count w by omega,pow_add]
    ring

lemma E_step (q : ℝ) (f : Bits (n+1) → ℝ) :
    E q f = q * E q (fun w => f (startBit true w)) +
      (1-q) * E q (fun w => f (startBit false w)) := by
  unfold E
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    (fun w => wt q w * f w),Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ w : Bits n, wt q (startBit true w) * f (startBit true w)) +
    (∑ w : Bits n, wt q (startBit false w) * f (startBit false w)) = _
  simp [wt_step,mul_assoc,mul_sum]

lemma prob_step (q : ℝ) (P : Bits (n+1) → Prop) :
    prob q P = q * prob q (fun w => P (startBit true w)) +
      (1-q) * prob q (fun w => P (startBit false w)) := E_step _ _

@[simp] lemma E_const (q c : ℝ) : E q (fun _ : Bits n => c) = c := by
  induction n with
  | zero => simp [E,wt,count]
  | succ n ih => rw [E_step,ih]; ring

lemma E_mono (hq : Bias q) {f g : Bits n → ℝ} (h : ∀ w, f w ≤ g w) :
    E q f ≤ E q g := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (wt_pos hq w).le

lemma E_congr (q : ℝ) {f g : Bits n → ℝ} (h : ∀ w, f w = g w) :
    E q f = E q g := congrArg (E q) (funext h)

lemma E_add (q : ℝ) (f g : Bits n → ℝ) :
    E q (fun w => f w + g w) = E q f + E q g := by simp [E,mul_add,sum_add_distrib]

lemma E_sub (q : ℝ) (f g : Bits n → ℝ) :
    E q (fun w => f w - g w) = E q f - E q g := by simp [E,mul_sub,sum_sub_distrib]

lemma E_mul (q c : ℝ) (f : Bits n → ℝ) :
    E q (fun w => c * f w) = c * E q f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma E_sum {ι : Type} (q : ℝ) (s : Finset ι) (f : ι → Bits n → ℝ) :
    E q (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, E q (f i) := by
  simp only [E,mul_sum]
  exact sum_comm

lemma prob_congr (q : ℝ) {P R : Bits n → Prop} (h : ∀ w, P w ↔ R w) :
    prob q P = prob q R := congrArg (prob q) (funext fun w => propext (h w))

lemma prob_mono (hq : Bias q) {P R : Bits n → Prop} (h : ∀ w, P w → R w) :
    prob q P ≤ prob q R := by
  apply E_mono hq
  intro w
  by_cases hw : P w
  · simp [hw,h w hw]
  simp [hw]
  split <;> norm_num

@[simp] lemma prob_true (q : ℝ) : prob q (fun _ : Bits n => True) = 1 := by simp [prob]

@[simp] lemma prob_false (q : ℝ) : prob q (fun _ : Bits n => False) = 0 := by simp [prob]

lemma prob_nonneg (hq : Bias q) (P : Bits n → Prop) : 0 ≤ prob q P :=
  (prob_false (n := n) q).symm.le.trans (prob_mono hq fun _ h => h.elim)

lemma prob_le_one (hq : Bias q) (P : Bits n → Prop) : prob q P ≤ 1 :=
  (prob_mono hq (R := fun _ => True) fun _ _ => trivial).trans (prob_true q).le

lemma prob_empty (q : ℝ) {P : Bits n → Prop} (h : ∀ w, ¬P w) : prob q P = 0 :=
  (prob_congr q (fun w => iff_false_intro (h w))).trans (prob_false q)

lemma prob_equiv (q : ℝ) (e : Equiv.Perm (Bits n)) (hw : ∀ w, count (e w) = count w)
    (P : Bits n → Prop) : prob q (fun w => P (e w)) = prob q P := by
  rw [prob_sum,prob_sum]
  apply Fintype.sum_equiv e
  intro w
  simp [wt,hw]

end

end Collatz.Rates
