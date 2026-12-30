module

public import CollatzRank.Cyclotomic
public import Mathlib.NumberTheory.Chebyshev

/-! An elementary, computable bound for the lcm of cyclotomic orders.
Small totients are handled together and large ones individually. -/

@[expose] public section
namespace CollatzRank
open Finset
noncomputable section

/-- Each prime power dividing n is at most twice φ(n). -/
theorem dvd_lcmUpto_totient {n t : ℕ} (hn : 0 < n) (ht : n.totient ≤ t) :
    n ∣ Nat.lcmUpto (2*t) := by
  rw [← Nat.factorization_prime_le_iff_dvd hn.ne' (Nat.lcmUpto_ne_zero _)]
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp]
  have hd : p^(n.factorization p) ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hφ := (Nat.le_of_dvd (Nat.totient_pos.mpr hn)
    (Nat.totient_dvd_of_dvd hd)).trans ht
  cases he : n.factorization p with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [he, Nat.totient_prime_pow_succ hp] at hφ
    apply Nat.le_log_of_pow_le hp.one_lt
    rw [pow_succ]
    calc
      _ ≤ p^k * (2*(p-1)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      _ = 2*(p^k*(p-1)) := by ring
      _ ≤ 2*t := Nat.mul_le_mul_left _ hφ

/-- A coarse inverse bound. Only the prime 2 needs the factor 2. -/
theorem le_twice_totient_sq (n : ℕ) : n ≤ 2*n.totient^2 := by
  suffices n ≤ 2*n.totient^2 ∧ (¬ 2 ∣ n → n ≤ n.totient^2) from this.1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp
    by_cases h1 : n = 1
    · subst n; simp
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    obtain ⟨h₂,hodd⟩ := ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm)
    by_cases he : p = 2
    · subst p
      refine ⟨?_,by simp⟩
      by_cases h : 2 ∣ m
      · rw [Nat.totient_mul_of_dvd h]; nlinarith
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
        simpa using Nat.mul_le_mul_left 2 (hodd h)
    have h₃ : 3 ≤ p := by have := hp.two_le; omega
    have hb : p * m.totient^2 ≤ (p*m).totient^2 := by
      have hl : p ≤ p.totient^2 := by
        rw [Nat.totient_prime hp]
        have : 2 ≤ p-1 := by omega
        nlinarith [show p-1+1 = p by omega]
      refine (Nat.mul_le_mul_right _ hl).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative p m) 2
    constructor
    · calc
        _ ≤ p * (2*m.totient^2) := Nat.mul_le_mul_left _ h₂
        _ = 2 * (p * m.totient^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hb
    · intro h
      exact (Nat.mul_le_mul_left p (hodd (fun hd => h (dvd_mul_of_dvd_right hd p)))).trans hb

def orderBound (d t : ℕ) := Nat.lcmUpto (2*t) * (2*d^2)^(d/(t+1))

theorem Orders.bound {D : Finset ℕ} {d : ℕ} (h : Orders D d) (hd : 0 < d) (t : ℕ) :
    D.lcm id ≤ orderBound d t := by
  let E := D.filter fun n => t < n.totient
  have hs : E ⊆ D := filter_subset _ _
  have he : E.card ≤ d/(t+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc
      _ = ∑ _i ∈ E, (t+1) := by simp
      _ ≤ ∑ n ∈ E, n.totient := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
      _ ≤ ∑ n ∈ D, n.totient := sum_le_sum_of_subset hs
      _ ≤ d := h.2
  have hx : D.lcm id ∣ Nat.lcmUpto (2*t) * ∏ n ∈ E, n := by
    apply Finset.lcm_dvd
    intro i hi
    by_cases hl : t < i.totient
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_filter.mpr ⟨hi,hl⟩)) _
    · exact dvd_mul_of_dvd_left (dvd_lcmUpto_totient (h.1 i hi) (by omega)) _
  have hp : 0 < ∏ n ∈ E, n := prod_pos (fun i hi => h.1 _ (hs hi))
  refine (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hp) hx).trans ?_
  apply Nat.mul_le_mul_left
  refine (prod_le_pow_card E id (2*d^2) ?_).trans (Nat.pow_le_pow_right (by positivity) he)
  intro i hi
  have hu : i.totient ≤ d :=
    (single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) (hs hi)).trans h.2
  exact (le_twice_totient_sq i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))

open Real in
theorem log_orderBound {d : ℕ} (hd : 0 < d) (t : ℕ) :
    log (orderBound d t) ≤
      (log 4 + 4) * (2*t) + (d:ℝ)/(t+1) * log (2*(d:ℝ)^2) := by
  have hp : 0 < Nat.lcmUpto (2*t) := Nat.lcmUpto_pos _
  unfold orderBound
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_pow,
    log_pow, ← Chebyshev.psi_eq_log_lcmUpto]
  push_cast
  refine add_le_add (Chebyshev.psi_le_const_mul_self (by positivity)) ?_
  have hl : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by nlinarith))
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self d (t+1)

end
end CollatzRank
