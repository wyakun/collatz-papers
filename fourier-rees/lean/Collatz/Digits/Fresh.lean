module

public import Collatz.Digits.Residues

/-!
# Fresh binary digits for varying odd multipliers
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {δ : ℝ} {e u : ℕ} (b : ℕ → ℕ)

/-- For any complete residue period and any long interval starting
at exponent a - d. No assumption of independent digit tests is made. -/
theorem fresh_digits (hd : δ < 1/8) (he : e ≤ 1) (hu : Odd u)
    {k P N : ℕ} (a d : ℕ) (hP : (2^e*u) * 3^P ≡ 2^e*u [MOD 4^(k+1)])
    (hN : 4^(k+1) ≤ N) :
    ((exceptional δ (2^e*u) b k P).card:ℝ) ≤ 4/3 * P * (9/10:ℝ)^k ∧
    ((exceptional δ (start k (2^e*u) a d) b k N).card:ℝ) ≤ 8/3 * N * (9/10:ℝ)^k := by
  refine ⟨period_exceptions b hd he hu k P (weight_period b hP),?_⟩
  rw [show start k (2^e*u) a d = 2^e * start k u a d by simp only [start,mul_assoc]]
  exact interval_exceptions b hd he (start_odd hu _ _ _) hN

end

end Collatz.Digits
