module

public import Collatz.NearbyTotals.Matrix

/-!
# A conditional rarity bound under a common future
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

variable {n K N : ℕ} {p : ℝ}

def rate (K : ℕ) := (9/10:ℝ)^K

lemma rate_pos (K : ℕ) : 0 < rate K := by rw [rate]; positivity
lemma rate_le (K : ℕ) : rate K ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem probability (h : Room p n (period K))
    (hn : 2*(tail K+span K+K) ≤ N) (u e : ℕ) (k : ℤ) (y : Bits N) :
    E p (fun x : Bits n => score (Bad K (u-count x) e k y)) ≤
      8 * rate K * E p (fun x : Bits n => score (Good K (u-count x) e k y)) := by
  rw [by_total p n (fun i => Bad K (u-i) e k y),
    by_total p n (fun i => Good K (u-i) e k y)]
  apply compare h
  · exact fun a ha => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)
  · intro a ha b hb hab
    obtain ⟨t,ht⟩ := (mem_filter.mp ha).2
    unfold Near at hab
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),
      ht.neighbor (by omega) (by omega) (by omega)⟩
  intro b _
  apply local_count (u:=u) (e:=e) (k:=k) (y:=y) hn b
  · exact fun a ha => (mem_filter.mp (mem_filter.mp ha).1).2
  exact fun a ha => And.symm (mem_filter.mp ha).2

end

end Collatz.NearbyTotals
