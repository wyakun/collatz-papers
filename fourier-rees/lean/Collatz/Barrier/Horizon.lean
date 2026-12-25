module

public import Collatz.Barrier.Potential

/-!
# Survival under a two-sided bound on jumps
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {I : Type*} (P : Sample I) (d : I → ℝ) {K a L r : ℝ}

/-- No infinite stopping time is used. At height at least a the payoff
dominates the entire horizon. Below it the one-step energy pays for
one unit of time and the inductive bound on the remaining steps. -/
theorem envelope_bound (hK : 0 ≤ K) (ha : 0 < a) (hL : 0 ≤ L)
    (hb : ∀ i ∈ P.labels, |d i| ≤ L)
    (hν : a*|P.mean d| ≤ r) (hv : 2*r ≤ variance P d)
    (n : ℕ) (hpay : 1+n/a*|P.mean d| ≤ K*r)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a+L) :
    n * survive P d n x ≤ envelope n K a L x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact envelope_nonneg le_rfl hK ha (by linarith) hx'
  | succ n ih =>
    rw [Nat.cast_succ] at hpay ⊢
    by_cases hi : a ≤ x
    · exact (mul_le_of_le_one_right (by positivity) (survive_le P d _ x)).trans
        (upper_exit (by positivity) hK ha hL hi hx')
    have hp : 1+n/a*|P.mean d| ≤ K*r := by
      refine le_trans ?_ hpay
      gcongr
      linarith
    have he : (n:ℝ) * survive P d (n+1) x ≤
        P.mean (fun i => envelope n K a L (x+d i)) := by
      rw [survive,mul_mean]
      refine P.mean_mono fun i h => ?_
      obtain ⟨hl,hu⟩ := abs_le.mp (hb i h)
      split
      · rename_i hg
        exact ih hp _ hg.le (by linarith)
      · rw [mul_zero]
        exact envelope_nonneg (by positivity) hK ha (by linarith) (by linarith)
    rw [add_mul,one_mul]
    refine (add_le_add he (survive_le P d _ x)).trans
      ((step P d (by positivity) hK ha hx (le_of_not_ge hi) hν hv hp).trans ?_)
    unfold envelope
    gcongr
    linarith

end

end Collatz.Barrier
