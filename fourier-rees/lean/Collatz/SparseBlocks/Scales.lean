module

public import Collatz.RealDecay.Main

/-!
# The sparse test length and the surrounding intervals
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

def period (K : ℕ) := 4^(K+1)
def tail (K : ℕ) := period K ^ 2
def span (K : ℕ) := period K ^ 8
def Active (p : ℝ) (K : ℕ) := 1 ≤ K ∧ p*(period K:ℝ)^10 ≤ 1

lemma period_pos (K : ℕ) : 0 < period K := by unfold period; positivity
lemma tail_pos (K : ℕ) : 0 < tail K := pow_pos (period_pos _) _
lemma span_pos (K : ℕ) : 0 < span K := pow_pos (period_pos _) _

lemma period_min (K : ℕ) : 4 ≤ period K := by
  unfold period
  exact (pow_one (4:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma period_length (K : ℕ) : K+1 < period K := Nat.lt_pow_self (by decide : 1 < 4)

lemma tail_le (K : ℕ) : tail K ≤ span K :=
  Nat.pow_le_pow_right (period_pos _) (by decide)

lemma tail_large (K : ℕ) : 2*period K + 2*K ≤ tail K - 1 := by
  have he : 4*period K ≤ tail K := Nat.mul_le_mul_right _ (period_min _) |>.trans_eq
    (sq (period K)).symm
  have := period_length K
  omega

lemma length_le (K : ℕ) : K+1 ≤ tail K := by
  have := tail_large K
  have := period_pos K
  omega

lemma full (K : ℕ) : tail K + span K + K ≤ 3*span K := by
  have := length_le K
  have := tail_le K
  omega

lemma decay (K : ℕ) : (3:ℤ)^(2*period K+2*K) ≤ 4^(tail K-1) :=
  (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℤ) ≤ 4) _).trans
    (pow_le_pow_right₀ (by norm_num) (tail_large K))

end

end Collatz.SparseBlocks
