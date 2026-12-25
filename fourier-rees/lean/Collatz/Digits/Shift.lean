module

public import Collatz.Digits.Lift

/-!
# Half a turn at the current precision
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {e i u : ℕ}

/-- The numerator may have one factor of two. Translation by this
amount keeps every lower base-four query and flips the top bit. -/
def offset (e i : ℕ) := 2^(2*i-e-1)

theorem flip (he : e ≤ 1) (hi : 2 ≤ i) (hu : Odd u) (j : ℕ) :
    ∃ z : ℕ, Odd z ∧ 2^e*u*3^(j+offset e i) = 2^e*u*3^j + 2*4^i*z := by
  let r := 2*i-e-2
  have hr : r+1 = 2*i-e-1 := by unfold r; omega
  have hr' : e+(r+3) = 1+2*i := by unfold r; omega
  have ht : (2:ℕ)^e * 2^(r+3) = 2*4^i := by
    rw [← pow_add,hr',pow_add,pow_one,pow_mul]
    rfl
  obtain ⟨z,hz,h⟩ := lift r
  have h3 : Odd ((3:ℕ)^j) := (show Odd (3:ℕ) from by decide).pow
  refine ⟨u*3^j*z,(hu.mul h3).mul hz,?_⟩
  rw [offset,← hr,pow_add (3:ℕ),h,← ht]
  ring

def query (u b i j : ℕ) : ℝ := ((u * 3^(j+b) : ℕ) : ℝ)/(4^(i+1):ℕ)

lemma query_period (u b j : ℕ) {k : ℕ} (hi : i ≤ k) :
    ∃ z : ℕ, query u b i (j+4^(k+1)) = query u b i j + z := by
  obtain ⟨z,hz⟩ := period k
  obtain ⟨v,hv⟩ := pow_dvd_pow (4:ℕ) (Nat.succ_le_succ hi)
  refine ⟨u*3^(j+b)*v*z,?_⟩
  unfold query
  rw [show j+4^(k+1)+b = j+b+4^(k+1) by omega,pow_add (3:ℕ),hz,hv]
  push_cast
  field_simp

end

end Collatz.Digits
