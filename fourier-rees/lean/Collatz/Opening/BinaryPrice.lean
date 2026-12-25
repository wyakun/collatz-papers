module

public import Collatz.Opening.Intermediate

/-!
# The total binary cost over all first observations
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

open Collatz.Subspace (numerator)
open BinaryExit (Break origin)

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

lemma loss_zero (h : ¬∃ x : Bits N, Miss p L u e k x) :
    E p (loss p L u e k (N:=N)) = 0 := by
  refine Eq.trans ?_ (E_const (n:=N) p 0)
  apply E_congr
  intro x
  rw [loss,score_zero (show ¬Miss p L u e k x from fun hh => h ⟨x,hh⟩),mul_zero]

theorem binary_sum (hp : Bias p) (hp' : p ≤ 1/2) (hn : 4*H ≤ N)
    (u e : ℕ) (k : ℤ) :
    (∑ L ∈ range H, E p (loss p L u e k (N:=N))) ≤ 2210 := by
  by_cases he : ∃ L < H, ∃ x : Bits N, Miss p L u e k x
  · obtain ⟨L,hl,x,h⟩ := he
    rw [sum_eq_single_of_mem L (mem_range.mpr hl)]
    · exact binary_mean hp hp' (by omega) h
    intro i hi hi'
    have := mem_range.mp hi
    apply loss_zero
    rintro ⟨y,hy⟩
    exact hi' (hy.unique h (by omega) (by omega))
  rw [sum_eq_zero fun L hl => loss_zero (show ¬∃ x : Bits N, Miss p L u e k x from
    fun h => he ⟨L,mem_range.mp hl,h⟩)]
  norm_num

end

end Collatz.Opening
