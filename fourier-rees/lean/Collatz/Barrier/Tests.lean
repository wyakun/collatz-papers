module

public import Collatz.Barrier.Law

/-!
# Two barrier inequalities on the binary cube
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {p : ℝ} {A B L r u : ℝ} {m n : ℕ}

/-- Upper bounds on both tests for the actual Bernoulli word of 2n bits.
The two extreme increments control the intermediate one. -/
theorem barriers (hp : Bias p) (hm : m = 2*n) (hn : 1 ≤ n) (hu : 0 ≤ u)
    (h : |A| ≤ L) (h' : |A+2*B| ≤ L) (hr : 0 < r) (hv : r ≤ B^2 * varBit p) :
    prob p (fun w : Bits m => ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < position A B w j) ≤
      L*factor L r*(1/Real.sqrt n+|drift A B p|) ∧
    prob p (fun w : Bits m => ∀ j : ℕ, 1 ≤ j → j ≤ n →
      position A B w j - drift A B p*j < u) ≤ (u+2*L)*factor (2*L) r / Real.sqrt n := by
  have hd : ∀ w ∈ (pairLaw hp).labels, |increment A B w| ≤ L :=
    fun w _ => pair_bound A B h h' w
  have hL := (abs_nonneg _).trans h
  have he : 2*r ≤ Barrier.variance (pairLaw hp) (increment A B) := by
    rw [pair_variance]
    gcongr
  constructor
  · have hw := positive _ _ hn hL hr hd he
    rw [pair_mean,← path_probability hp A B hm] at hw
    unfold path at hw
    simpa only [zero_add] using hw
  · have hw := maximum _ _ hn hL hr hu hd he
    rw [reversed_increment,← path_probability hp _ _ hm] at hw
    exact (prob_congr p fun w => (reversed_path A B u w).symm).le.trans hw

end

end Collatz.Barrier
