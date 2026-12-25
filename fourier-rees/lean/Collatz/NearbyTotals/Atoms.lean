module

public import Collatz.SparseBlocks.Future

/-!
# The total as a finite mixture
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

variable {n : ℕ}

def spike (a b : ℕ) : ℝ := if b = a then 1 else 0

lemma spike_mean (p : ℝ) (n a : ℕ) :
    E p (fun x : Bits n => spike a (count x)) = atom p n a := by
  apply E_congr
  intro x
  by_cases h : count x = a <;> simp [spike,h]

theorem total_mean (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    E p (fun x : Bits n => f (count x)) =
      ∑ a ∈ range (n+1), atom p n a * f a := by
  have he (x : Bits n) : f (count x) =
      ∑ a ∈ range (n+1), f a * spike a (count x) := by simp [spike,show count x < n+1 by have := count_le x; omega]
  rw [E_congr p he,E_sum p _ (fun a x => f a * spike a (count x))]
  apply sum_congr rfl
  intro a _
  rw [E_mul,spike_mean,mul_comm]

lemma next_atom (p : ℝ) (n a : ℕ) : atom p (n+1) (a+1) =
    p*atom p n a + (1-p)*atom p n (a+1) := by
  simp only [← spike_mean,E_step p (fun x : Bits (n+1) => spike (a+1) (count x))]
  simp [spike,count_step,Nat.add_comm 1]

end

end Collatz.NearbyTotals
