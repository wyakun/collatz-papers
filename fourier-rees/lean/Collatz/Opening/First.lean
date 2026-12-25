module

public import Collatz.Opening.Balance

/-!
# The first white observation
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

structure First (g : Grid) (k : ℤ) (L : ℕ) : Prop where
  black : ∀ j < L, ¬White g k j
  white : White g k L

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

lemma First.unique {L' : ℕ} (h : First g k L) (h' : First g k L') : L = L' := by
  rcases lt_trichotomy L L' with he|he|he
  · exact (h'.black _ he h.white).elim
  · exact he
  exact (h.black _ he h'.white).elim

lemma all_black (h : ¬∃ L < H, First g k L) : ∀ j < H, ¬White g k j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih => exact fun hw => h ⟨j,hj,⟨fun i hi => ih i hi (by omega),hw⟩⟩

lemma First.unseen (h : First g k L) : seen g k L = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hh : whiteAt g δ k i ≠ true := h.black _ (mem_range.mp hi)
  simp [Bool.eq_false_iff.mpr hh]

lemma First.seen (h : First g k L) (K : ℕ) :
    Watch.seen g k (L+(K+1)) = Watch.seen (segment g L) k (K+1) := by
  rw [Watch.seen_add,h.unseen,zero_add]

lemma First.one (h : First g k L) (hn : L < N) : 1 ≤ Watch.seen g k N := by
  have hh := single_le_sum (f := fun j => (whiteAt g δ k j).toNat)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hn)
  rwa [show whiteAt g δ k L = true from h.white] at hh

lemma first_sum (g : Grid) (k : ℤ) (H : ℕ) :
    (∑ L ∈ range H, score (First g k L)) ≤ 1 := by
  by_cases h : ∃ L < H, First g k L
  · obtain ⟨L,ht,hL⟩ := h
    rw [sum_eq_single_of_mem L (mem_range.mpr ht)]
    · exact score_le _
    intro j _ hj
    exact ite_eq_right fun ha => hj (First.unique ha hL)
  rw [sum_eq_zero (fun j hj => show score (First g k j) = 0 from
    ite_eq_right fun hh => h ⟨j,mem_range.mp hj,hh⟩)]
  norm_num

end

end Collatz.Opening
