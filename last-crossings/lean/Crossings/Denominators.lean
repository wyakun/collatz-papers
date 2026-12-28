module
public import Crossings.Blocks
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! From two rational endpoints to one denominator in the interior of
a block window. The affine orbit is not required to have the given parities. -/
@[expose] public section
namespace Crossings.Alphabet
open Function

def RationalPath (P : Alphabet) (w : ℕ → Colour) (z : ℕ → ℚ) (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → P.B * z (i+1) = P.A * z i + (P.D (w i) : ℚ)

variable {P : Alphabet} {w : ℕ → Colour} {z : ℕ → ℚ} {a b : ℕ}

/-- Clear the complete word between arbitrary boundaries of a rational path. -/
theorem clear_path (h : P.RationalPath w z a b) {i j : ℕ} (l : a ≤ i)
    (m : i ≤ j) (r : j ≤ b) :
    ∃ d : ℤ, (P.B:ℚ)^(j-i) * z j = (P.A:ℚ)^(j-i) * z i + d := by
  induction j, m using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ j hj ih =>
    obtain ⟨d,hd⟩ := ih (by omega)
    refine ⟨(P.A:ℤ)*d + (P.B:ℤ)^(j-i)*P.D (w j), ?_⟩
    push_cast
    rw [show j+1-i = j-i+1 by omega, pow_succ, mul_assoc, h _ (by omega) r,
      mul_add, mul_left_comm, hd, pow_succ]
    ring

/-- Archimedean control in the reverse direction. One bound works for
every boundary, regardless of the number of blocks. -/
theorem reverse_bound (h : P.RationalPath w z a b) (expands : P.B < P.A)
    {M : ℚ} (right : |z b| ≤ M) (digits : ∀ c, |(P.D c:ℚ)| ≤ M)
    {i : ℕ} (l : a ≤ i) (r : i ≤ b) : |z i| ≤ M := by
  induction r using Nat.decreasingInduction with
  | self => exact right
  | of_succ i hi ih =>
    have hx : (P.A:ℚ)*z i = (P.B:ℚ)*z (i+1) - P.D (w i) := by
      rw [h i l hi, add_sub_cancel_right]
    have hn : 0 ≤ M := (abs_nonneg _).trans right
    have h1 : (P.B:ℚ)+1 ≤ P.A := by exact_mod_cast expands
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < P.A by
      exact_mod_cast (Nat.zero_lt_of_lt expands))
    calc
      (P.A:ℚ)*|z i| = |(P.A:ℚ)*z i| := by rw [abs_mul, Nat.abs_cast]
      _ ≤ |(P.B:ℚ)*z (i+1)| + |(P.D (w i):ℚ)| := by rw [hx]; exact abs_sub _ _
      _ ≤ (P.B:ℚ)*M + M := by
        rw [abs_mul, Nat.abs_cast]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) (digits _)
      _ ≤ P.A*M := by nlinarith

theorem combine_coprime {u v : ℕ} (co : Nat.Coprime u v) (x : ℚ)
    {s t : ℤ} (l : (u:ℚ) * x = s) (r : (v:ℚ) * x = t) :
    ∃ y : ℤ, x = y := by
  obtain ⟨c,d,h⟩ := co.isCoprime
  have h' : (c:ℚ)*u + (d:ℚ)*v = 1 := by exact_mod_cast h
  refine ⟨c*s+d*t, ?_⟩
  push_cast
  rw [← l, ← r, ← mul_assoc, ← mul_assoc, ← add_mul, h', one_mul]

/-- The odd part q of the left denominator clears all cuts farther
from the end than the two-part of the right denominator. -/
theorem common_odd_denominator (h : P.RationalPath w z a b)
    {l : ℕ} (hb : P.B = 2^l) (lp : 0 < l) :
    ∃ q : ℕ, Odd q ∧ q ≤ (z a).den ∧ ∀ i, a ≤ i → i ≤ b →
      (z b).den < 2^(l*(b-i)) → ∃ y : ℤ, (q:ℚ) * z i = y := by
  obtain ⟨s,q,oq,left⟩ := Nat.exists_eq_two_pow_mul_odd (z a).den_ne_zero
  obtain ⟨t,p,op,right⟩ := Nat.exists_eq_two_pow_mul_odd (z b).den_ne_zero
  refine ⟨q,oq,by rw [left]; exact Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  intro i ai ib small
  have pos : 0 < p := Nat.pos_of_ne_zero (by intro ep; simp [ep] at op)
  have ht : t ≤ l*(b-i) := by
    by_contra! gt
    have hle := Nat.pow_le_pow_right (n := 2) (by decide) gt.le
    rw [right] at small
    exact (not_le.mpr small) (hle.trans (Nat.le_mul_of_pos_right _ pos))
  obtain ⟨d,hd⟩ := clear_path h le_rfl ai ib
  obtain ⟨e,he⟩ := clear_path h ai ib le_rfl
  have h0 := (z a).den_mul_eq_num
  have h1 := (z b).den_mul_eq_num
  rw [left] at h0
  rw [right] at h1
  rw [hb, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at hd he
  push_cast at h0 h1
  have co : Nat.Coprime (2^(l*(i-a)+s)) (P.A^(b-i)*p) := by
    have base : Nat.Coprime 2 P.A := by
      have div : 2 ∣ P.B := hb ▸ dvd_pow_self 2 lp.ne'
      exact P.prime.of_dvd_left div
    exact ((base.pow_right _).mul_right (Nat.coprime_two_left.mpr op)).pow_left _
  apply combine_coprime co _
    (s := (P.A:ℤ)^(i-a)*(z a).num + 2^s*q*d)
    (t := (q:ℤ)*(2^(l*(b-i)-t)*(z b).num-p*e))
  · push_cast
    rw [pow_add, ← h0]
    linear_combination (2:ℚ)^s*q * hd
  · push_cast
    rw [← h1, ← mul_assoc ((2:ℚ)^(l*(b-i)-t)), ← mul_assoc ((2:ℚ)^(l*(b-i)-t)), ← pow_add, Nat.sub_add_cancel ht]
    linear_combination -(q:ℚ)*p * he

/-- Extraction of actual integer witnesses for the block test. -/
theorem integer_witness (h : P.RationalPath w z a b)
    {l c : ℕ} (hb : P.B = 2^l) (lp : 0 < l) (expands : P.B < P.A)
    (cb : c ≤ b) (room : (z b).den < 2^(l*(b-c)))
    {M : ℚ} (right : |z b| ≤ M) (digits : ∀ u, |(P.D u:ℚ)| ≤ M) :
    ∃ (q : ℕ) (y : ℕ → ℤ), IsCoprime (P.B:ℤ) (q:ℤ) ∧ q ≤ (z a).den ∧
      ∀ i, a ≤ i → i < c → P.Follows w q y i ∧
        ((y i).natAbs:ℚ) ≤ (z a).den*M := by
  obtain ⟨q,oq,hq,H⟩ := common_odd_denominator h hb lp
  have aux (i) : ∃ y : ℤ, a ≤ i → i ≤ c → (q:ℚ)*z i = y := by
    by_cases hi : a ≤ i ∧ i ≤ c
    · obtain ⟨y,e⟩ := H i hi.1 (by omega) (room.trans_le (Nat.pow_le_pow_right
        (by decide) (Nat.mul_le_mul_left l (by omega))))
      exact ⟨y, fun _ _ => e⟩
    · exact ⟨0, fun a b => (hi ⟨a,b⟩).elim⟩
  choose y hy using aux
  have co : Nat.Coprime P.B q := hb.symm ▸ (Nat.coprime_two_left.mpr oq).pow_left l
  refine ⟨q,y,co.isCoprime,hq,?_⟩
  intro i ai ic
  have h0 := hy i ai ic.le
  have h1 := hy (i+1) (by omega) ic
  constructor
  · unfold Follows
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← h0, ← h1]
    linear_combination (q:ℚ)* h i ai (by omega)
  · rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← h0,
      abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hq)
      (reverse_bound h expands right digits ai (by omega)) (abs_nonneg _) (by positivity)
end Crossings.Alphabet
