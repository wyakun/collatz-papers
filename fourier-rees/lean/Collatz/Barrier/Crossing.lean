module

public import Collatz.Barrier.Reversal

/-!
# A first-crossing atom on the binary cube
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {p : ℝ} {A B z L r : ℝ} {m n t j k : ℕ}

theorem cut_probability (hp : Bias p) (P : Bits (m+n) → Prop) (h : m = 2*j) (hj : j ≤ t)
    (he : ∀ w, P w → count w = k ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → 0 < position A B w i) :
    prob p P ≤ (1 / varBit p) / rt n *
      prob p (fun u : Bits m => ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 < position A B u i) := by
  classical
  unfold prob
  rw [E_append,← E_mul]
  refine E_mono hp (fun u => ?_)
  by_cases hh : ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 < position A B u i
  · rw [ite_eq_left hh,mul_one]
    exact last_atom hp u P (fun v hv => (he _ hv).1)
  rw [ite_eq_right hh,mul_zero]
  apply le_of_eq
  apply prob_empty
  intro v hv
  exact hh (restricted_prefix u v h.symm.le fun i hi hi' => (he _ hv).2 i hi (hi'.trans hj))

theorem first_crossing (hp : Bias p) (z : ℝ) (k : ℕ)
    (ht : m = 2*t) (hj : 1 ≤ j) (hj' : j ≤ t)
    (h : |A| ≤ L) (h' : |A+2*B| ≤ L) (hr : 0 < r) (hv : r ≤ B^2 * varBit p) :
    prob p (crossing A B z t k (m := m)) ≤ (1 / varBit p) / rt (m-2*j) *
      (L*factor L r*(1/Real.sqrt j+|drift A B p|)) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2*j ≤ m by omega)
  rw [show m-2*j=n by omega]
  rw [hn,← prob_rev]
  refine (cut_probability hp _ rfl hj'
    (fun w => reverse_positive w (hn.symm.trans ht) (A := A) (B := B) (z := z) (k := k))).trans ?_
  have h₀ := varBit_pos hp
  have h₁ := rt_pos n
  exact mul_le_mul_of_nonneg_left
    (barriers hp rfl hj (le_refl 0) h h' hr hv).1 (by positivity)

end

end Collatz.Barrier
