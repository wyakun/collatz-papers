module

public import Collatz.SparseBlocks.Active

/-!
# Local tests after a smoothing block
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {N : ℕ}

/-- Test on a word starting just after a randomized block of pairs. -/
structure Dark (K u e : ℕ) (k : ℤ) (y : Bits N) (t : ℕ) : Prop where
  start : tail K ≤ t
  stop : t < tail K + span K
  black : ∀ j < t, ¬White (grid u e y) k j
  zero : ones y (2*(t-tail K)) = ones y (2*t)

structure Trigger (K u e : ℕ) (k : ℤ) (y : Bits N) (t : ℕ)
    : Prop extends Dark K u e k y t where
  white : White (grid u e y) k t
  few : 4*seen (segment (grid u e y) t) k (K+1) < K

def Bad (K u e : ℕ) (k : ℤ) (y : Bits N) :=
  ∃ t, Trigger K u e k y t

def Good (K u e : ℕ) (k : ℤ) (y : Bits N) :=
  ∃ j < tail K + span K, White (grid u e y) k j

variable {u e K t j : ℕ} {k : ℤ} {y : Bits N}

lemma Dark.pos (h : Dark K u e k y t) : 0 < t :=
  (tail_pos K).trans_le h.start

lemma Dark.constant (h : Dark K u e k y t)
    (h₁ : t-tail K ≤ j) (h₂ : j ≤ t) :
    ones y (2*j) = ones y (2*t) :=
  le_antisymm (Exchange.ones_mono _ (by omega))
    (h.zero.symm.le.trans (Exchange.ones_mono y (Nat.mul_le_mul_left 2 h₁)))

lemma Dark.modulus (h : Dark K u e k y t)
    (h₁ : t-tail K ≤ j) (h₂ : j ≤ t) :
    (grid u e y).A j = (grid u e y).A t := by
  change (3:ℤ)^(u-ones y (2*j)) = 3^(u-ones y (2*t))
  rw [h.constant h₁ h₂]

end

end Collatz.SparseBlocks
