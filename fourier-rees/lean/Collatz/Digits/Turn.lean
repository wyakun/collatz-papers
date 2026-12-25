module

public import Collatz.Digits.Bases

/-!
# Translations preserving all lower precision tests
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {b c v d D A : ℕ}

def value (b c A d j : ℕ) := ((A*b^j:ℕ):ℝ) / ((c^d:ℕ):ℝ)

namespace Bases

variable (h : Bases b c v)
include h

lemma nonzero : 0 < c := h.prime.pos

theorem step (hA : ¬ c ∣ A) (hd : v < d) (j : ℕ) :
    ∃ z : ℕ, ¬ c ∣ z ∧
      A*b^(j+2*c^(d-1-v)) = A*b^j + c^(d-1)*z := by
  obtain ⟨z,hz,he⟩ := h.shift (d-1-v)
  refine ⟨A*b^j*z,?_,?_⟩
  · intro hc
    rcases h.prime.dvd_mul.mp hc with hc | hc
    · exact (h.prime.dvd_mul.mp hc).elim hA (fun e => h.unit (h.prime.dvd_of_dvd_pow e))
    exact hz hc
  rw [show d-1-v+v=d-1 by omega] at he
  rw [pow_add,he]
  ring

theorem lower (hA : ¬ c ∣ A) (hd : v < d) {s : ℕ} (hs : s < d) (j : ℕ) :
    ∃ z : ℕ, value b c A s (j+2*c^(d-1-v)) = value b c A s j + z := by
  have hc := h.nonzero
  obtain ⟨z,_,he⟩ := h.step hA hd j
  obtain ⟨k,hk⟩ := pow_dvd_pow c (show s ≤ d-1 by omega)
  refine ⟨k*z,?_⟩
  unfold value
  rw [he,hk]
  push_cast
  field_simp

theorem current (hA : ¬ c ∣ A) (hd : v < d) (j : ℕ) :
    ∃ z : ℕ, ¬ c ∣ z ∧
      value b c A d (j+2*c^(d-1-v)) = value b c A d j + (z:ℝ)/c := by
  have hc := h.nonzero
  obtain ⟨z,hz,he⟩ := h.step hA hd j
  refine ⟨z,hz,?_⟩
  unfold value
  rw [he,show c^d=c^(d-1)*c by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  push_cast
  field_simp

lemma periodic (hd : d ≤ D) (j : ℕ) :
    ∃ z : ℕ, value b c A d (j+2*c^D) = value b c A d j + z := by
  have hc := h.nonzero
  obtain ⟨z,_,he⟩ := h.shift D
  obtain ⟨k,hk⟩ := pow_dvd_pow c (show d ≤ D+v by omega)
  refine ⟨A*b^j*k*z,?_⟩
  unfold value
  rw [pow_add b,he,hk]
  push_cast
  field_simp

end Bases

end

end Collatz.Digits
