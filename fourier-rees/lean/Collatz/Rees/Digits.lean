module

public import Collatz.Rees.Residues

/-!
# Consecutive binary digits in Rees's raw sum

Each coefficient is defined using only a finite residue. Their
partial sums agree with the negative inverse at every precision.
The quotient identity keeps the carry at the left edge of a block.
-/

@[expose] public section

namespace Collatz.Rees

open Finset

variable {i : ℕ}

lemma N_add (a b : ℕ) : N (a+b) = N a * N b := Nat.pow_add _ _ _
lemma M_add (a b : ℕ) : M (a+b) = M a * M b := Nat.pow_add _ _ _

theorem z_truncate (hi : 0 < i) (L p : ℕ) : z i (L+p) % N L = z i L := by
  have hd : N L ∣ N (L+p) := ⟨N p,N_add _ _⟩
  apply z_unique hi (Nat.mod_lt _ (N_pos _))
  exact (((Nat.mod_modEq _ _).mul_left _).add_right _).trans ((z_mod hi (L+p)).of_dvd hd)

/-- Coefficient of 2^j in the expansion of −3⁻ⁱ. -/
def digit (i j : ℕ) := z i (j+1) / N j

lemma digit_lt (i j : ℕ) : digit i j < 2 :=
  Nat.div_lt_of_lt_mul (by rw [← show N (j+1) = N j * 2 from N_add j 1]; exact z_lt i _)

lemma next_digit (hi : 0 < i) (j : ℕ) :
    z i (j+1) = z i j + N j * digit i j := by
  have h := Nat.mod_add_div (z i (j+1)) (N j)
  rw [z_truncate hi] at h
  exact h.symm

def block (i L p : ℕ) := ∑ j ∈ range p, N j * digit i (L+j)

theorem block_identity (hi : 0 < i) (L p : ℕ) :
    z i (L+p) = z i L + N L * block i L p := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [← Nat.add_assoc,next_digit hi (L+p),ih,N_add]
    simp only [block,sum_range_succ]
    ring

theorem initial_digits (hi : 0 < i) (p : ℕ) : block i 0 p = z i p := by
  have h0 : z i 0 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (z_lt i 0))
  simpa only [Nat.zero_add,h0,show N 0 = 1 from rfl,one_mul] using
    (block_identity hi 0 p).symm

theorem block_lt (hi : 0 < i) (L p : ℕ) : block i L p < N p := by
  have h := z_lt i (L+p)
  rw [N_add,block_identity hi] at h
  exact (Nat.mul_lt_mul_left (N_pos L)).mp (by omega)

/-- The translated block gives the ternary residue modulo 2^p,
with no discarded integer in the equation before reduction. -/
theorem translated (hi : 0 < i) (L p : ℕ) :
    w i L + M i * block i L p = N p * w i (L+p) := by
  have h := unit hi (L+p)
  rw [block_identity hi,N_add] at h
  apply Nat.eq_of_mul_eq_mul_left (N_pos L)
  rw [mul_add,unit hi]
  linarith only [h]

end Collatz.Rees
