module

public import Collatz.Sliding.Targets

/-!
# An upper bound from all visible whites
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

lemma witness (p : ℝ) (K D u e : ℕ) (k : ℤ) (x : Bits N) (hn : 2*D ≤ N) :
    testing p K D (finds K u e k x) ⊆ (whites D (grid u e x) k).biUnion (before K) := by
  intro m hm
  obtain ⟨_,hd,⟨i,hi,hw⟩⟩ := testing_iff.mp hm
  have hl : length K = tail K + span K + K := rfl
  refine mem_biUnion.mpr ⟨m+i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
  · exact (part_white u e k x (by omega : 2*(m+length K) ≤ N) (by omega : i ≤ length K)).mpr hw
  rw [before,mem_Ico]
  omega

theorem visibility (p : ℝ) (K D u e : ℕ) (k : ℤ) (x : Bits N) (hn : 2*D ≤ N) :
    total p K D (finds K u e k x) ≤ 2*(span K:ℝ)*seen (grid u e x) k D := by
  have he := (card_le_card (witness p K D u e k x hn)).trans card_biUnion_le
  have hh := he.trans (sum_le_sum fun t _ => before_size K t)
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  rw [testing_card,whites_eq]
  exact_mod_cast hh

end

end Collatz.Sliding
