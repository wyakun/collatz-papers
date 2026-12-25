module

public import Collatz.Digits.Fresh
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Translation steps for both reading directions
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

/-- For the multiplier b and digit base c, the first moving digit of
a power with exponent 2*c^r occurs at position r+v, indexed from 0. -/
structure Bases (b c v : ℕ) : Prop where
  prime : Nat.Prime c
  small : c ≤ 3
  unit : ¬ c ∣ b
  shift : ∀ r : ℕ, ∃ z : ℕ, ¬ c ∣ z ∧ b^(2*c^r) = 1+c^(r+v)*z

theorem binary : Bases 3 2 3 := by
  refine ⟨Nat.prime_two,by decide,by decide,fun r => ?_⟩
  obtain ⟨z,hz,h⟩ := lift r
  refine ⟨z,?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.odd_iff.mp hz]
    decide
  rw [pow_succ'] at h
  exact h

theorem ternary : Bases 2 3 1 := by
  refine ⟨Nat.prime_three,by decide,by decide,?_⟩
  intro r
  induction r with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨z,hz,h⟩ := ih
    let a := 3^r
    let U := a*z^2+a^2*z^3
    refine ⟨z+3*U,?_,?_⟩
    · intro hd
      exact hz ((Nat.dvd_add_iff_left (dvd_mul_right (3:ℕ) U)).mpr hd)
    rw [pow_succ (3:ℕ) r,← mul_assoc,pow_mul,h]
    unfold U a
    simp only [pow_succ]
    ring

end

end Collatz.Digits
