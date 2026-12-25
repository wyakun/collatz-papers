module

public import Collatz.SparseBlocks.Transfer

/-!
# Counting the exceptions on three complete periods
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

variable {K z : ℕ}

lemma one_period (hz : ¬4 ∣ z) (f : ℕ → ℕ) (K : ℕ) :
    ∑ j ∈ range (period K), BinaryExit.few z f K j ≤
      4/3*(period K:ℝ)*(9/10:ℝ)^K := by
  obtain ⟨e,u,he,hu,rfl⟩ := BinaryExit.low_power hz
  have ht : ∀ j, Digits.hits δ (2^e*u) f (K+1) (j+period K) =
      Digits.hits δ (2^e*u) f (K+1) j := Digits.hits_period _ _ _ le_rfl
  have hh := Digits.period_exceptions f (show δ < 1/8 by norm_num [Precision.δ]) he hu K
    (period K) (by intro j; simp only [Digits.weight,ht])
  rw [Digits.exceptional] at hh
  simp only [BinaryExit.few,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact hh

theorem three_periods (hz : ¬4 ∣ z) (f : ℕ → ℕ) (K s : ℕ) :
    ∑ j ∈ range (period K*3), BinaryExit.few z f K (s+j) ≤
      4*(period K:ℝ)*(9/10:ℝ)^K := by
  have ht (j : ℕ) : BinaryExit.few z f K (j+period K) = BinaryExit.few z f K j := by
    simp only [BinaryExit.few,period,Digits.hits_period _ _ _ le_rfl]
  have ht' (j : ℕ) : BinaryExit.few z f K (s+(j+period K)) =
      BinaryExit.few z f K (s+j) := by rw [← Nat.add_assoc,ht]
  rw [Digits.multi_period (f:=fun j => BinaryExit.few z f K (s+j)) ht',
    Digits.translate_sum ht]
  push_cast
  linarith only [one_period hz f K]

end

end Collatz.SparseBlocks
