module

public import CollatzRank.PowerDivisor
public import CollatzRank.ScaledOrbit

/-! The final 2-adic descent for an affine state recurrence. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem odd_at_zero {B : ℤ[X]} {p h : ℕ} (hp : 0 < p) (hd : B ∣ X^p-C (3^h)) :
    Odd (B.coeff 0) := by
  obtain ⟨F,hF⟩ := hd
  have he := congrArg (fun g : ℤ[X] => g.coeff 0) hF
  rw [coeff_sub,coeff_X_pow,ite_eq_right hp.ne,coeff_C_zero,coeff_zero_eq_eval_zero,eval_mul,
    ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at he
  have ho : Odd (3:ℤ) := ⟨1,by decide⟩
  apply (Int.odd_mul.mp (show Odd (B.coeff 0*F.coeff 0) from ?_)).1
  rw [← he,zero_sub]
  exact ho.pow.neg

theorem reverse_div {B : ℤ[X]} (hB : Odd (B.coeff 0)) {R : ℕ} {z : ℕ → ℤ}
    (h : ∀ t < R, intFilter B z t = 0) (hz : ∀ i, 2^i ∣ z i) :
    ∀ i, 2^R ∣ z i := by
  suffices hh : ∀ k i, R ≤ i+k → 2^R ∣ z i from fun i => hh R i (by omega)
  intro k
  induction k with
  | zero => exact fun i hi => (pow_dvd_pow (2:ℤ) hi).trans (hz i)
  | succ k ih =>
    intro i hi
    by_cases hR : R ≤ i
    · exact (pow_dvd_pow (2:ℤ) hR).trans (hz i)
    have he := h i (by omega)
    rw [intFilter,Finset.sum_range_succ',Nat.add_zero,add_comm,add_eq_zero_iff_eq_neg] at he
    apply hB.isCoprime_two.symm.pow_left.dvd_of_dvd_mul_left
    rw [he]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (ih _ (by omega)) _

theorem affine_filtered_bound {A : ℤ[X]} {s p : ℕ} {x : ℤ} (hx : 0 < x)
    (hp : 0 < p) (hd : A ∣ X^s*(X^p-C 1)) (i : ℕ) :
    |2^i*intFilter A (orbit x) i| ≤ (x+1)*3^(i+A.natDegree) := by
  let u (j : ℕ) := 2^i*orbit x (i+j)
  have hu (j : ℕ) : |u j| ≤ (x+1)*3^i*2^j := by
    rw [abs_of_pos (show 0 < u j from mul_pos (by positivity) (orbit_pos hx _))]
    induction j with
    | zero =>
      rw [pow_zero,mul_one,mul_comm (x+1)]
      exact (mul_le_mul_of_nonneg_left (show orbit x i ≤ orbit x i+1 by omega)
        (by positivity : (0:ℤ) ≤ 2^i)).trans (orbit_growth hx i)
    | succ j ih =>
      have hb : orbit x (i+(j+1)) ≤ 2*orbit x (i+j) := by
        have hpos := orbit_pos hx (i+j)
        rw [← Nat.add_assoc,orbit]; split <;> omega
      dsimp [u] at ih ⊢
      rw [pow_succ]
      linear_combination 2^i*hb + 2*ih
  have h₁ : |(1:ℤ)| ≤ 1^p := by simp
  have h₂ := power_divisor_bound hp hd h₁ (by decide) (by positivity : 0 ≤ (x+1)*3^i)
    (by decide : (0:ℤ) ≤ 2) (u := u) (fun j _ => hu j)
  have he : intFilter A u 0 = 2^i*intFilter A (orbit x) i := by
    rw [intFilter,intFilter,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add];dsimp [u];ring
  rw [he, mul_assoc (x+1),show (2:ℤ)+1 = 3 by decide,← pow_add] at h₂
  exact h₂

theorem int_vanish {v : ℤ} {R : ℕ} (h : 2^R ∣ v) (hl : |v| < 2^R) : v = 0 := by
  rcases le_total 0 v with h₀ | h₀
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h₀ ((abs_lt.mp hl).2) h
  · have he : -v = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt
      (by omega) (by have := (abs_lt.mp hl).1; omega) (dvd_neg.mpr h)
    omega

end
end CollatzRank
