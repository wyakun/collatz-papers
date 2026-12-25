module

public import Collatz.RealDecay.Polynomial

/-!
# A pointwise majorant for the real branch
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

variable {H N i n u e t r : ℕ} {p β : ℝ} {k : ℤ} {x : Bits N}

lemma covered (h : Exit x u e k H r t)
    (hi : Nat.log 2 (r+1) = i) (hn : level i = n) (hu : 1 ≤ i)
    (hc : 20*seen (grid u e x) k (Watch.length r) ≤ n) (p β : ℝ) :
    1 ≤ allowance p β n H (threshold u e k) x := by
  have hl := low hi hn h.twice hu
  have ht := (base_pos n).trans_le hl
  rw [allowance]
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  by_cases hw : |(ones x (2*t):ℝ)-2*p*t| ≤ width n
  · apply le_add_of_nonneg_of_le (deviations_nn _ _ _ _)
    rw [allCandidates,max_eq_right (h.nonneg ht)]
    exact h.recorded hi hn hu hw hc
  exact le_add_of_le_of_nonneg (large_error x (high hi hn h.time) h.budget hw)
    (candidates_nn _ _ _ _ _)

lemma exp_small (hβ : 0 < β) {j : ℕ} (h : ¬ 20*j ≤ n) :
    exp (-β*j) ≤ exp (-(β/20)*n) := by
  have he : (n:ℝ) < 20*j := by exact_mod_cast not_le.mp h
  exact exp_le_exp.mpr (by linarith only [mul_lt_mul_of_pos_left he hβ])

theorem majorize (hβ : 0 < β) (hu : 1 ≤ i) (hn : level i = n) (hN : 6*H ≤ N)
    (p : ℝ) (u e : ℕ) (k : ℤ) (x : Bits N) :
    BinaryExit.realPart β H i k (grid u e x) ≤ allowance p β n H (threshold u e k) x := by
  rw [BinaryExit.realPart]
  split
  · rename_i hd
    rw [oneScale]
    split
    · rename_i hc
      obtain ⟨t,ht⟩ := first_point hN rfl hc.1 hd
      by_cases hw : 20*seen (grid u e x) k (Watch.length (cut (grid u e x) k H)) ≤ n
      · refine le_trans (exp_le_one_iff.mpr ?_) (covered ht hc.2 hn hu hw p β)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact le_add_of_nonneg_of_le (add_nonneg (deviations_nn _ _ _ _) (candidates_nn _ _ _ _ _))
        (exp_small hβ hw)
    exact allowance_nn _ _ _ _ _ _
  exact allowance_nn _ _ _ _ _ _

end

end Collatz.RealDecay
