module

public import Collatz.NearbyTotals.Neighbors

/-!
# The binomial comparison by double counting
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

variable {n T : ℕ} {p r : ℝ} {S G : Finset ℕ}

theorem compare (h : Room p n T)
    (hs : ∀ a ∈ S, a ≤ n)
    (hg : ∀ a ∈ S, ∀ b, b ≤ n → Near T a b → b ∈ G)
    (hc : ∀ b ∈ G, ((S.filter (fun a => Near T a b)).card:ℝ) ≤ 4*T*r) :
    ∑ a ∈ S, atom p n a ≤ 8*r* ∑ b ∈ G, atom p n b := by
  have h₁ := sum_le_sum (fun a ha => rows h a (hs a ha) (hg a ha))
  rw [← mul_sum,sum_comm] at h₁
  have h₂ := sum_le_sum (fun b hb => columns (n:=n) h.bias b (hc b hb))
  rw [← mul_sum,← mul_sum] at h₂
  have hT : (0:ℝ) < T := by exact_mod_cast (h.size : 0 < T)
  apply le_of_mul_le_mul_left _ hT
  exact (h₁.trans h₂).trans_eq (by ring)

def score (P : Prop) : ℝ := if P then 1 else 0

def totalSet (n : ℕ) (f : ℕ → Prop) := (range (n+1)).filter f

lemma by_total (p : ℝ) (n : ℕ) (f : ℕ → Prop) :
    E p (fun x : Bits n => score (f (count x))) =
      ∑ a ∈ totalSet n f, atom p n a := by
  rw [total_mean p n (fun i => score (f i))]
  simp [score,totalSet,sum_filter]

end

end Collatz.NearbyTotals
