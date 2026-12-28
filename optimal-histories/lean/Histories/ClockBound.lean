module

public import Histories.Labels

/-! A record has a linearly bounded binary duration. Deleting the first gap puts the start in a strip of width one third. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def numerator (k z : ℕ) := (2:ℝ)^dur k z * bias k z

lemma numerator_step (n x : ℕ) :
    numerator (n+1) x = 3*numerator n x + 2^dur n x := by
  rw [numerator,numerator,bias_succ,dur_succ,pow_add,up]
  field_simp

lemma numerator_one (x : ℕ) : numerator 1 x = 1 := by
  rw [numerator_step]
  simp [numerator,bias,gain]

lemma power_le_numerator (hw : Win n x) : (2:ℝ)^dur n x ≤ 4 * numerator n x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.depth.ne'
  have h := record_floor (actual hw.1 k.succ)
    (t := 0) ⟨hw.2.1,hw.2.2,by rw [zero_mul]; exact sub_nonneg.mpr hw.2.2.le⟩
  rw [numerator]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^dur k.succ x)]

lemma numerator_bound (hw : Win (k+1) x) : numerator (k+1) x ≤ 7^k := by
  induction k with
  | zero => simp [numerator_one]
  | succ k ih =>
    have hp : Win (k+1) x := hw.prefix (Nat.succ_pos _)
    rw [numerator_step,pow_succ]
    linarith only [power_le_numerator hp,ih hp]

theorem duration_bound (hw : Win (k+1) x) :
    2^dur (k+1) x ≤ 4*7^k ∧ k+1 ≤ dur (k+1) x ∧ dur (k+1) x < 3*(k+1) := by
  have h : 2^dur (k+1) x ≤ 4*7^k := by
    exact_mod_cast (power_le_numerator hw).trans
      (mul_le_mul_of_nonneg_left (numerator_bound hw) (by norm_num))
  refine ⟨h,dur_ge hw.1 _,?_⟩
  have hh : (4:ℕ)*7^k < 2^(3*(k+1)) := by
    rw [Nat.mul_succ,pow_add,pow_mul]
    have h₁ := Nat.pow_le_pow_left (by decide : 7 ≤ 8) k
    have h₂ : 0 < 8^k := by positivity
    norm_num
    omega
  exact lt_of_not_ge fun h' => hh.not_ge ((Nat.pow_le_pow_right (by decide) h').trans h)

lemma residual_eq (hw : Win n x) :
    (U^[n] x:ℝ) - table n (U^[n] x) = gain n x*x := by
  rw [← hw.2.1,bias,sub_sub_cancel]

theorem record_strip (hw : Win (k+1) x) (he : U^[k+1] x = y) :
    (x:ℝ) < 2^dur (k+1) x * ((y:ℝ)-table k y)/3^(k+1) ∧
      2^dur (k+1) x * ((y:ℝ)-table k y)/3^(k+1) ≤ (x:ℝ)+1/3 := by
  subst y
  have hp := hw.2.2
  rw [Nat.add_sub_cancel,bias] at hp
  have h := margin_le (actual hw.1 (k+1))
  rw [bias] at h
  have hg := gain_pos (k+1) x
  rw [show (2:ℝ)^dur (k+1) x * ((U^[k+1] x:ℝ)-table k (U^[k+1] x))/3^(k+1) =
    ((U^[k+1] x:ℝ)-table k (U^[k+1] x))/gain (k+1) x by rw [gain];field_simp,
    lt_div_iff₀ hg,div_le_iff₀ hg]
  constructor <;> linarith only [hp,h]

lemma record_ceiling (hw : Win (k+1) x) :
    table k (U^[k+1] x) < table (k+1) (U^[k+1] x) := by
  rw [← hw.2.1]
  exact hw.2.2

end
end Collatz.Histories
