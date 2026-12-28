module

public import Histories.Solver
public import Histories.ShortTest

/-! The winning label and its clock are recovered from the two consecutive integer row values. The Boolean veto test is equivalent to the original existential condition. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma winner_row (hw : Win n x) (he : U^[n] x = y) :
    row n y = price n x (dur n x) := by
  subst y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.depth.ne'
  apply Nat.cast_injective (R := ℝ)
  rw [row_exact (odd_iter hw.1 _),residual_eq hw,scaled_price (duration_bound hw).2.2.le]

theorem decode (hw : Win n x) (he : U^[n] x = y) :
    row n y / 3^n = 2^(3*n-dur n x)*x ∧
      ordCompl[2] (row n y / 3^n) = x ∧
      3*n - (row n y / 3^n).factorization 2 = dur n x := by
  have hp : row n y / 3^n = 2^(3*n-dur n x)*x := by
    rw [winner_row hw he,price,mul_assoc,Nat.mul_div_cancel_left _ (by positivity),mul_comm]
  have ho : ¬ 2 ∣ x := by have := hw.1; omega
  have hd : dur n x < 3*n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.depth.ne'
    exact (duration_bound hw).2.2
  refine ⟨hp,?_,?_⟩
  · rw [hp,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two ho]
  rw [hp,Nat.factorization_mul (by positivity) (nat_pos hw.1).ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd ho]
  omega

theorem decoded_iff (hy : y%2 = 1) :
    row (k+1) y < 8 * row k y ∧ ordCompl[2] (row (k+1) y / 3^(k+1)) = x ↔
      Win (k+1) x ∧ U^[k+1] x = y := by
  rw [row_increase hy]
  constructor
  · rintro ⟨ht,hx⟩
    obtain ⟨z,hw,he⟩ := row_exists hy ht
    rw [← hx,(decode hw he).2.1]
    exact ⟨hw,he⟩
  rintro ⟨hw,rfl⟩
  exact ⟨hw.pos,(decode hw rfl).2.1⟩

theorem veto_exact (hx : x%2 = 1) (k : ℕ) :
    vetoTest k x (U^[k+1] x) (dur (k+1) x) = true ↔ Vetoed (k+1) x := by
  rw [veto_iff hx (Nat.succ_pos k),← not_lt, signed_positive hx,
    Nat.succ_sub_one,bias,not_lt,vetoTest,decide_eq_true_eq,
    ← Nat.cast_le (α := ℝ)]
  push_cast
  rw [row_exact (odd_iter hx _),gain,div_mul_eq_mul_div]
  have h : (0:ℝ) < 2^(3*k) := by positivity
  rw [sub_le_comm,le_div_iff₀ (by positivity),Nat.succ_eq_add_one]
  constructor
  · intro h'
    apply (mul_le_mul_iff_right₀ h).mp
    linarith only [h']
  intro h'
  linarith only [mul_le_mul_of_nonneg_left h' h.le]

theorem rise_test (hk : 0 < k) :
    least k < least (k+1) ↔
      vetoTest k (least k) (U^[k+1] (least k)) (dur (k+1) (least k)) = true :=
  (single_endpoint hk).trans (veto_exact (least_wins hk).1 _).symm

end
end Collatz.Histories
