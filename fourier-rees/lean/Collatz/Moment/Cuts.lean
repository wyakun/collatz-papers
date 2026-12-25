module

public import Collatz.Moment.Packing
public import Collatz.Subspace.Counting

/-!
# Two readings of the same character at each cut
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

/-- A j = b^(P* - P j), B j = c^(Q* - Q j). The factors u j and v j
give the costs of pair j, whereas U and V are the factors for a
mixed pair. All indices here refer to the forward order of cuts. -/
structure Cuts where
  A : ℕ → ℕ
  B : ℕ → ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  U : ℕ
  V : ℕ
  dropA : ∀ j, A j = A (j+1) * u j
  dropB : ∀ j, B j = B (j+1) * v j
  pos : 0 < U
  powers : ∀ j, Opposite (A j) (B j)
  inverse : ∀ j, Opposite (A j) V

namespace Cuts

variable (G : Cuts)

def Z (k j : ℕ) := numerator (G.A j) G.V ((k:ℤ)*G.B j)

def W (k j : ℕ) := centered (G.U*G.A j) ((k:ℤ)*G.B j)

def z (k j : ℕ) := (G.Z k j:ℝ)/G.A j

def w (k j : ℕ) := (G.W k j:ℝ)/((G.U:ℝ)*G.A j)

lemma a_pos (j : ℕ) : 0 < (G.A j:ℤ) := (G.powers j).pos.1

lemma V_pos : 0 < (G.V:ℤ) := (G.inverse 0).pos.2

lemma U_pos : 0 < (G.U:ℤ) := by exact_mod_cast G.pos

theorem Z_mod (k j : ℕ) : G.V*G.Z k j ≡ (k:ℤ)*G.B j [ZMOD G.A j] :=
  numerator_mod (G.inverse j) _

theorem W_mod (k j : ℕ) : G.W k j ≡ (k:ℤ)*G.B j [ZMOD (G.U:ℤ)*G.A j] :=
  centered_mod _ _

lemma Z_size (k j : ℕ) : -(G.A j:ℤ) < 2*G.Z k j ∧ 2*G.Z k j ≤ G.A j :=
  centered_bounds (G.a_pos j) _

lemma W_size (k j : ℕ) :
    -((G.U:ℤ)*G.A j) < 2*G.W k j ∧ 2*G.W k j ≤ (G.U:ℤ)*G.A j :=
  centered_bounds (mul_pos G.U_pos (G.a_pos j)) _

end Cuts

end

end Collatz.Moment
