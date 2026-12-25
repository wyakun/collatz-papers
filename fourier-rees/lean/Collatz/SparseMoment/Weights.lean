module

public import Collatz.Opening.Reduction

/-!
# Mixing parameters independent of the sparse bias
-/

@[expose] public section

namespace Collatz.SparseMoment

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open Opening (discount scale)
open NearbyTotals (bonus)

noncomputable section

def q (β : ℝ) := min (1/64) (β/1000)

def amount (β : ℝ) := q β * bonus * Opening.scale / 2

def r (β p : ℝ) := q β * bonus * p
def s (β : ℝ) := 20 * q β

variable {β p : ℝ}

lemma q_pos (hβ : 0 < β) : 0 < q β := lt_min (by norm_num) (by positivity)
lemma q_le (β : ℝ) : q β ≤ 1/64 := min_le_left _ _
lemma q_bound (β : ℝ) : 1000 * q β ≤ β := by
  have h : q β ≤ β/1000 := min_le_right _ _
  linarith

lemma amount_pos (hβ : 0 < β) : 0 < amount β := by
  have := q_pos hβ
  have := Opening.scale_pos
  rw [amount,bonus]
  positivity

lemma r_pos (hβ : 0 < β) (hp : Bias p) : 0 < r β p := by
  have := q_pos hβ
  have := hp.1
  rw [r,bonus]
  positivity

lemma s_pos (hβ : 0 < β) : 0 < s β := mul_pos (by norm_num) (q_pos hβ)

lemma joint (hβ : 0 < β) (hp : Bias p) : r β p + s β ≤ 1 := by
  rw [r,s,bonus]
  linarith only [q_le β,mul_le_mul_of_nonneg_left hp.2.le (q_pos hβ).le]

end

end Collatz.SparseMoment
