module

public import Collatz.SparseBlocks.Time

/-!
# The intermediate and long ranges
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

variable {K L : ℕ} {p : ℝ}

lemma active_of_short (hp : Bias p) (hk : 1 ≤ K) (hi : index L = K)
    (hl : p * √((L:ℝ)+1) < 1) : Active p K := by
  refine ⟨hk,le_trans (mul_le_mul_of_nonneg_left ?_ hp.1.le) hl.le⟩
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact_mod_cast index_power hk hi

lemma period_real (K : ℕ) : (4:ℝ) ≤ period K := by exact_mod_cast period_min K

lemma Active.small (h : Active p K) (hp : Bias p) :
    p * (period K:ℝ)^3 ≤ 1 := by
  have hl : (1:ℝ) ≤ period K := by linarith [period_real K]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 10)) hp.1.le).trans h.2

theorem Active.rare (h : Active p K) (hp : Bias p) :
    (10/9:ℝ)^K * (2*(tail K:ℝ)*p) ≤ 2 := by
  have ht : (10/9:ℝ)^K ≤ period K := by
    rw [period,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (10/9:ℝ) ≤ 4) K).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (mul_le_mul_of_nonneg_right ht (by have := hp.1; positivity)).trans ?_
  rw [tail,Nat.cast_pow]
  linarith only [h.small hp]

end

end Collatz.SparseBlocks
