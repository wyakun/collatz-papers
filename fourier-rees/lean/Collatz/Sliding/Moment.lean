module

public import Collatz.NearbyTotals.Blocks

/-!
# Averaging the residue classes of starts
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

variable {p : ℝ} {K N : ℕ}

theorem windows (hp : Bias p) (hp' : p ≤ 1/2) (u e : ℕ) (k : ℤ)
    (T : Finset ℕ) (hT : ∀ t ∈ T, 2*(t+size p K) ≤ N) :
    E p (fun x : Bits N => exp ((∑ t ∈ T, test p K u e k t x) / size p K)) ≤ 1 := by
  let C (r : ℕ) := T.filter (fun t => t % size p K = r)
  let b (r : ℕ) (x : Bits N) := exp (∑ t ∈ C r, test p K u e k t x)
  have hd := size_pos p K
  have h (x : Bits N) :
      (size p K:ℝ) * exp ((∑ t ∈ T, test p K u e k t x) / size p K) ≤
        ∑ r ∈ range (size p K), b r x := by
    have he := Opportunities.exp_mean hd (fun r => ∑ t ∈ C r, test p K u e k t x)
    have hh := sum_fiberwise_of_maps_to (s := T) (t := range (size p K))
      (g := fun t => t % size p K)
      (fun t _ => mem_range.mpr (Nat.mod_lt _ hd)) (fun t => test p K u e k t x)
    unfold C at he
    rw [hh] at he
    exact he
  apply le_of_mul_le_mul_left _ (show 0 < (size p K:ℝ) by positivity)
  rw [← E_mul]
  apply (E_mono hp h).trans
  rw [E_sum]
  have hu (r : ℕ) : E p (b r) ≤ 1 :=
    spaced hp hp' u e k r (C r) (fun t ht =>
      ⟨hT t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
  exact (sum_le_sum (s := range (size p K)) fun r _ => hu r).trans_eq (by simp)

end

end Collatz.Sliding
