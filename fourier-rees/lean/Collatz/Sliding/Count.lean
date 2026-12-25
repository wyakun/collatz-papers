module

public import Collatz.Sliding.Starts

/-!
# Rare observations and their possible starting positions
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

variable {N : ℕ}

/-- A white observation with a long black past, a constant final modulus
and few white observations in the test to its right. -/
structure Rare (K u e : ℕ) (k : ℤ) (x : Bits N) (t : ℕ) : Prop where
  start : tail K + span K ≤ t
  black : ∀ j < t, t ≤ j + (tail K + span K) → ¬White (grid u e x) k j
  zero : ones x (2*(t-tail K)) = ones x (2*t)
  white : White (grid u e x) k t
  few : 4*seen (segment (grid u e x) t) k (K+1) < K

def number (K H u e : ℕ) (k : ℤ) (x : Bits N) :=
  ∑ t ∈ range H, score (Rare K u e k x t)

lemma number_nn (K H u e : ℕ) (k : ℤ) (x : Bits N) : 0 ≤ number K H u e k x :=
  sum_nonneg fun _ _ => score_ge _

variable {u e t t' K H m : ℕ} {k : ℤ} {x : Bits N}

lemma Rare.far (h : Rare K u e k x t) (h' : Rare K u e k x t') (ht : t < t') :
    t + (tail K + span K) < t' := by
  by_contra! hle
  exact h'.black t ht hle h.white

def choices (K t : ℕ) := Ico (t+1-(tail K+span K)) (t+1-tail K)

lemma Rare.card (h : Rare K u e k x t) : (choices K t).card = span K := by
  have := h.start
  rw [choices,Nat.card_Ico]
  omega

lemma choices_iff : m ∈ choices K t ↔ m+tail K ≤ t ∧ t < m+(tail K+span K) := by
  rw [choices,mem_Ico]
  omega

end

end Collatz.Sliding
