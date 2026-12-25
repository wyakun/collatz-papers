module

public import Collatz.SparseBlocks.Digit

/-!
# An exceptional set at a common binary unit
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

variable {K N t u e a b : ℕ} {k : ℤ} {y : Bits N}

lemma test_fail (h : Trigger K (u-a) e k y t)
    (hn : 2*(tail K+span K+K) ≤ N)
    {z : ℕ} (hz : (4:ℤ)^(K+1) ∣ (grid (u-a) e y).num k (t-1) + 3^(u-past y t)*(z:ℤ)) :
    4*Digits.hits δ z (later y t) (K+1) a < K := by
  have he : Digits.hits δ z (later y t) (K+1) a ≤
      seen (segment (grid (u-a) e y) t) k (K+1) := by
    unfold Digits.hits seen
    apply sum_le_sum
    intro j hj
    split
    · rename_i hh
      have h₁ := test_white h hn hz (Nat.le_of_lt_succ (mem_range.mp hj)) hh
      change whiteAt (segment (grid (u-a) e y) t) δ k j = true at h₁
      rw [h₁]
      exact le_rfl
    exact Nat.zero_le _
  exact (Nat.mul_le_mul_left 4 he).trans_lt h.few

theorem neighbors (h : Trigger K (u-a) e k y t)
    (hn : 2*(tail K+span K+K) ≤ N) :
    ∃ z : ℕ, ¬4 ∣ z ∧ ∀ b, a ≤ b+2*period K → b ≤ a+2*period K →
      Bad K (u-b) e k y → 4*Digits.hits δ z (later y t) (K+1) b < K := by
  obtain ⟨z,hz,hz'⟩ := BinaryExit.unit_exists h.unit (u-past y t) K
  refine ⟨z,hz,?_⟩
  rintro b hab hba ⟨s,h'⟩
  have he := h.same_time h' (by omega) hab hba
  subst s
  have ht := h.stop
  rw [common_num h.toDark h'.toDark (by omega) hab hba] at hz'
  exact test_fail h' hn hz'

end

end Collatz.SparseBlocks
