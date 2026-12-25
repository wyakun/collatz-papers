module

public import Collatz.Fourier.Cosine

/-!
# Odd quotients at dyadic powers of three
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

/-- A power-of-two shift in the exponent multiplies the residue
by one plus an odd multiple of a specified power of two. -/
theorem lift (r : ℕ) :
    ∃ z : ℕ, Odd z ∧ (3:ℕ)^(2^(r+1)) = 1 + 2^(r+3)*z := by
  induction r with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨z,hz,e⟩ := ih
    refine ⟨z+2^(r+2)*z^2,?_,?_⟩
    · exact hz.add_even ((Nat.even_pow.mpr ⟨even_two,(by omega : r+2 ≠ 0)⟩).mul_right _)
    rw [pow_succ (2:ℕ) (r+1),pow_mul,e]
    simp only [pow_succ]
    ring

lemma period (k : ℕ) : ∃ z : ℕ, 3^(4^(k+1)) = 1 + 4^(k+1)*z := by
  obtain ⟨z,_,e⟩ := lift (2*k+1)
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
  refine ⟨4*z,?_⟩
  rw [show 2*(k+1) = 2*k+1+1 by omega,e]
  rw [show 2*k+1+3 = (2*k+1+1)+2 by omega,pow_add]
  ring

end

end Collatz.Digits
