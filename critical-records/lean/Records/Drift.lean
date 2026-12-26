module

public import Collatz.Exchange.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Predictable mismatches on independent finite bits

Before reading a bit the state decides whether that bit counts. A
mismatch contributes -1 on true and +1 on false. There is no conditioning
on the existence of a competing history.
-/

@[expose] public section

namespace Collatz.B2.Predictable

open Rates Powers Real Classical

noncomputable section

variable {σ : Type} (gate : σ → Bool) (step : σ → Bool → σ)

def sumOn (f : Bool → ℝ) : {n : ℕ} → σ → Bits n → ℝ
  | 0, _, _ => 0
  | n+1, z, w => (if gate z then f (w 0) else 0) +
      sumOn f (n := n) (step z (w 0)) (fun i => w i.succ)

def sign (bit : Bool) : ℝ := if bit then -1 else 1

def xi (p a : ℝ) := p * exp (-a) + (1-p) * exp a

variable {p a : ℝ} {n : ℕ}

lemma xi_pos (hp : Bias p) (a : ℝ) : 0 < xi p a :=
  add_pos (mul_pos hp.1 (exp_pos _)) (mul_pos hp.compl.1 (exp_pos _))

theorem xi_lt_one (hp : Bias p) (hb : 1/2 < p) :
    xi p ((2*p-1)/4) < 1 := by
  let a := (2*p-1)/4
  have h : 0 < a := by unfold a; linarith
  have hu : a ≤ 1/2 := by unfold a; linarith [hp.2]
  have h₁ := mul_le_mul_of_nonneg_left (Exchange.exp_upper (show -a ≤ 1/2 by linarith)) hp.1.le
  have h₂ := mul_le_mul_of_nonneg_left (Exchange.exp_upper hu) hp.compl.1.le
  have h₃ : p * exp (-a) + (1-p) * exp a ≤ 1 - 2*a^2 := by
    apply (add_le_add h₁ h₂).trans
    unfold a
    exact le_of_eq (by ring)
  exact h₃.trans_lt (by nlinarith)

def moment (p a : ℝ) (z : σ) (w : Bits n) :=
  exp (a * sumOn gate step sign z w -
       log (xi p a) * sumOn gate step (fun _ => 1) z w)

lemma moment_step (hp : Bias p) (a : ℝ) (z : σ) (b : Bool) (w : Bits n) :
    moment gate step p a z (startBit b w) =
      (if gate z then exp (a * sign b) / xi p a else 1) *
      moment gate step p a (step z b) w := by
  unfold moment
  simp only [sumOn, startBit, Fin.cons_zero, Fin.cons_succ]
  split
  · rw [show exp (a * sign b) / xi p a = exp (a * sign b - log (xi p a)) by
      rw [exp_sub, exp_log (xi_pos hp a)], ← exp_add]
    congr 1
    ring
  · simp

theorem moment_mean (hp : Bias p) (a : ℝ) (z : σ) (n : ℕ) :
    E p (fun w : Bits n => moment gate step p a z w) = 1 := by
  induction n generalizing z with
  | zero => simp [moment, sumOn]
  | succ n ih =>
    rw [E_step]
    simp only [moment_step gate step hp, E_mul, ih, mul_one]
    cases gate z
    · simp
    · simp only [ite_true, sign, Bool.false_eq_true, ite_false, mul_neg, mul_one]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_self (xi_pos hp a).ne'

/-- For any predictable choice, the cost of many mismatches without
the corresponding decrease is exponentially small in the number used. -/
theorem tail (hp : Bias p) (ha : 0 < a) (hx : xi p a < 1)
    (z : σ) (n : ℕ) (L m : ℝ) :
    prob p (fun w : Bits n => -L ≤ sumOn gate step sign z w ∧
                  m ≤ sumOn gate step (fun _ => 1) z w) ≤
      exp (a * L + log (xi p a) * m) := by
  let K := exp (a * L + log (xi p a) * m)
  have hK : 0 < K := exp_pos _
  have hlog := log_neg (xi_pos hp a) hx
  have he : E p (fun w : Bits n => K * moment gate step p a z w) = K := by
    rw [E_mul, moment_mean gate step hp, mul_one]
  refine le_trans ?_ he.le
  unfold prob
  apply E_mono hp
  intro w
  split
  · rename_i hw
    unfold K moment
    rw [← exp_add, one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hw.1 ha.le,
                   mul_le_mul_of_nonpos_left hw.2 hlog.le]
  · exact (mul_pos hK (exp_pos _)).le

end

end Collatz.B2.Predictable
