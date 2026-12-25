module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The accelerated map on odd numbers

The map is total on natural numbers. Orbit statements below use odd inputs.
-/

@[expose] public section

namespace Collatz

/-- Odd (fully accelerated) map on positive odd inputs. -/
def U (x : ℕ) := ordCompl[2] (3*x+1)

@[simp] theorem U_one : U 1 = 1 := by
  change ordCompl[2] (2^2) = 1
  exact Nat.ordCompl_self_pow Nat.prime_two

lemma odd_step {x : ℕ} (hx : x % 2 = 1) :
    (U x) % 2 = 1 ∧ ∃ a : ℕ, 0 < a ∧ 2^a * U x = 3*x+1 := by
  have ho : ¬2 ∣ U x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*x+1 ≠ 0)
  have hy : U x % 2 = 1 := by omega
  let a := (3*x+1).factorization 2
  have he : 2^a * U x = 3*x+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  refine ⟨hy, a, ?_, he⟩
  by_contra! h
  have h0 := Nat.eq_zero_of_le_zero h
  rw [h0, pow_zero, one_mul] at he
  omega

lemma step_coprime {x y a : ℕ} (h : 2^a * y = 3*x+1) : x.Coprime y := by
  apply Nat.coprime_of_dvd'
  intro p _ hx hy
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_right hy (2^a)) (dvd_mul_of_dvd_right hx 3)
  rwa [h,Nat.add_sub_cancel_left] at hd

end Collatz
