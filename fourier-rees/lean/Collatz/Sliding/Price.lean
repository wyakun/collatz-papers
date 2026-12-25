module

public import Collatz.Sliding.Geometric

/-!
# The deterministic inequality on each word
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

variable {u e t t' K H m D N : ℕ} {k : ℤ} {x : Bits N} {p : ℝ}

def penalty (p : ℝ) (M H u e : ℕ) (k : ℤ) (x : Bits N) :=
  ∑ K ∈ scales p M, ((K:ℝ)+1)*number K H u e k x

lemma penalty_nn (p : ℝ) (M H u e : ℕ) (k : ℤ) (x : Bits N) :
    0 ≤ penalty p M H u e k x := by
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (number_nn _ _ _ _ _ _)

def bill (p : ℝ) (M H D u e : ℕ) (k : ℤ) (x : Bits N) :=
  bonus*p*penalty p M H u e k x - 200*p*seen (grid u e x) k D - 20*bonus

theorem aggregate (hp : Bias p) (M H u e : ℕ) (k : ℤ) (x : Bits N)
    (hd : 2*H ≤ D) (hn : 2*D ≤ N) :
    bill p M H D u e k x ≤
      ∑ K ∈ scales p M, weight p K * average p K D u e k x := by
  have h := sum_le_sum (s:=scales p M)
    (fun K _ => individual hp K H u e k x hd hn)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left (weight_sum hp M) (show 0 ≤ bonus by norm_num [bonus])
  have h₂ := mul_le_mul_of_nonneg_left (rate_sum p M)
    (show 0 ≤ 2*p*seen (grid u e x) k D by have := hp.1; positivity)
  unfold bill penalty
  linarith only [h,h₁,h₂]

end

end Collatz.Sliding
