module

public import Collatz.Basic.Parity

/-!
# First descent and endpoint tests on the dyadic parameter block

Survival is a weak inequality at every positive prefix. The offset bound
excludes equality at all these times, which makes the strict word test exact.
-/

@[expose] public section

namespace Collatz.Powers

open Function

variable {d t m j : ℕ}

def Survives (y t : ℕ) : Prop := ∀ j, 0 < j → j ≤ t → y ≤ T^[j] y

def Safe (w : Bits t) : Prop := ∀ j, 0 < j → j ≤ t → 2^j < 3^(ones w j)

def High (w : Bits t) : Prop := 2^t < 3^(ones w t)

lemma power_start (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m) :
    3^t-2^t < m^d-1 := by
  have h2 : 0 < 2^t := Nat.pow_pos (by decide)
  have h3p : 0 < 3^t := Nat.pow_pos (by decide)
  have h3 : 3^t < 4^t := Nat.pow_lt_pow_left (by decide) ht.ne'
  have h4 : 4^t ≤ m^d := by
    calc
      4^t = (2^t)^2 := by rw [← Nat.pow_mul,Nat.mul_comm t,Nat.pow_mul]
      _ ≤ m^2 := Nat.pow_le_pow_left hm _
      _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < m) hd
  omega

theorem shifted_sign (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m)
    (hj : 0 < j) (hj' : j ≤ t) :
    let y := m^d-1
    (y < T^[j] y ↔ 2^j < 3^(ones (bits y t) j)) ∧
    (T^[j] y < y ↔ 3^(ones (bits y t) j) < 2^j) ∧ T^[j] y ≠ y := by
  dsimp only
  rw [ones_bits _ hj']
  exact sign_test (power_start hd ht hm) hj hj'

theorem actual_survival (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m) :
    Survives (m^d-1) t ↔ Safe (bits (m^d-1) t) := by
  constructor
  · intro h j hj hj'
    obtain ⟨he,_,hne⟩ := shifted_sign hd ht hm hj hj'
    exact he.mp (lt_of_le_of_ne (h j hj hj') (Ne.symm hne))
  · intro h j hj hj'
    exact ((shifted_sign hd ht hm hj hj').1.mpr (h j hj hj')).le

theorem actual_endpoint (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m) :
    m^d-1 < T^[t] (m^d-1) ↔ High (bits (m^d-1) t) :=
  (shifted_sign hd ht hm ht le_rfl).1

theorem Safe.high {w : Bits t} (hw : Safe w) (ht : 0 < t) : High w :=
  hw t ht le_rfl

end Collatz.Powers
