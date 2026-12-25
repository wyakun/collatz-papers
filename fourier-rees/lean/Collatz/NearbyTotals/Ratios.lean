module

public import Collatz.NearbyTotals.Slopes

/-!
# Iterating a small loss in either direction
-/

@[expose] public section

namespace Collatz.NearbyTotals

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks

noncomputable section

variable {p : ℝ} {n T a t : ℕ}

lemma march {s j u w y : ℝ} (hs : 0 < s) (hj : 0 ≤ j) (hu : 0 ≤ u)
    (h₁ : (s-j)*u ≤ s*w) (h₂ : (s-1)*w ≤ s*y) (h : 1 ≤ s) :
    (s-(j+1))*u ≤ s*y := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left h₂ hs.le,mul_nonneg hj hu]

theorem walk (s : ℕ) (f : ℕ → ℝ) (hs : 1 ≤ s) (hf : 0 ≤ f 0)
    (h : ∀ j < s, (2*(s:ℝ)-1)*f j ≤ 2*s*f (j+1))
    (ht : t ≤ s) : f 0 ≤ 2*f t := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have ha : 0 < (s:ℝ) := by linarith
  have hl : (2*(s:ℝ)-t)*f 0 ≤ 2*s*f t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ]
      exact march (by positivity) (by positivity) hf (ih (by omega)) (h t ht) (by linarith)
  apply le_of_mul_le_mul_left _ ha
  have ht' : (t:ℝ) ≤ s := by exact_mod_cast ht
  linarith only [hl,mul_le_mul_of_nonneg_right ht' hf]

end

end Collatz.NearbyTotals
