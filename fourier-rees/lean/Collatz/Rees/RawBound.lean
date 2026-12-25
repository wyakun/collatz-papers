module

public import Collatz.Rees.Unwrapped
public import Collatz.Fourier.Coefficients
public import Collatz.Rees.Characters

/-!
# Relative error for the simultaneous unreduced residues
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

variable {I : Type*}

def rawError (P : Sample I) (G : I → Schedule) (s h p : ℕ) :=
  ∑ j ∈ (rect (M h) (N p)).erase (0,0),
    ‖P.coefficient (fun i => (G i).phase s h p j.1 j.2)‖

theorem raw_bound (P : Sample I) (G : I → Schedule) (s h p a b : ℕ) :
    |(K h p:ℝ)*P.prob (fun i => (G i).Z s ≡ a [MOD M h] ∧
      (G i).W s ≡ b [MOD N p]) - 1| ≤ rawError P G s h p := by
  rw [mul_comm,K,Nat.cast_mul]
  exact P.product_error (fun i => (G i).Z s) (fun i => (G i).W s) (M_pos h) (N_pos p) a b

end

end Collatz.Rees
