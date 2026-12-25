module

public import Collatz.BinaryExit.Average

/-!
# Splitting at a deterministic loss of divisibility
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p β : ℝ} {u e K i t H n : ℕ} {k : ℤ}

def lost (β : ℝ) (H i : ℕ) (k : ℤ) (g : Grid) :=
  if (4:ℤ)^cut g k H ∣ g.num k 0 then 0 else oneScale β H i k g

lemma seen_mono (g : Grid) (k : ℤ) : Monotone (seen g k) := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

lemma loss_point (hβ : 0 < β) (hn : 6*H ≤ n) (x : Bits n)
    (hb : Break (numerator (3^u) (2^e) k) t) (hK : K ≤ i) :
    lost β H i k (grid u e x) ≤ indicator u e k t K x + exp (-(β/4)*K) := by
  have h0 := indicator_nn u e k t K x
  rw [lost]
  split
  · positivity
  rename_i hnd
  rw [origin] at hnd
  rw [oneScale]
  split
  · rename_i hc
    obtain ⟨s,he,hs,hv⟩ := at_cut x hn hc.1 hnd
    have heq := hb.unique hs
    subst t
    by_cases hd : dim u e k s K x
    · rw [indicator,ite_eq_left hd]
      exact le_add_of_le_of_nonneg (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (exp_pos _).le
    have hh : K ≤ 4 * seen (grid u e x) k (s+1+(K+1)) :=
      le_of_not_gt (fun h => hd ⟨hv,h⟩)
    have hm := seen_mono (grid u e x) k (show s+1+(K+1) ≤
        Watch.length (cut (grid u e x) k H) by unfold Watch.length; rw [hc.2,he]; omega)
    have hy : (K:ℝ) ≤ 4 * (seen (grid u e x) k (Watch.length (cut (grid u e x) k H)):ℝ) :=
      by exact_mod_cast hh.trans (Nat.mul_le_mul_left 4 hm)
    apply le_add_of_nonneg_of_le h0
    exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hy hβ.le])
  positivity

end

end Collatz.BinaryExit
