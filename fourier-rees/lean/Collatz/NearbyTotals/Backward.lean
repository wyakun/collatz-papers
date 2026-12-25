module

public import Collatz.NearbyTotals.Forward

/-!
# Weights for counting incidences of neighboring totals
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

def Near (T a b : ℕ) := a ≤ b+T ∧ b ≤ a+T

def matrix (p : ℝ) (n T a b : ℕ) : ℝ :=
  if Near T a b then min (atom p n a) (2*atom p n b) else 0

lemma matrix_nn {p : ℝ} (hp : Bias p) (n T a b : ℕ) :
    0 ≤ matrix p n T a b := by
  rw [matrix]
  split
  · exact le_min (atom_nonneg hp _ _) (mul_nonneg (by norm_num) (atom_nonneg hp _ _))
  exact le_rfl

variable {p : ℝ} {n T a : ℕ}

theorem Room.neighbors (h : Room p n T) (ha : a ≤ n) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(range T) ∧
      ∀ j ∈ range T, f j ≤ n ∧ Near T a (f j) ∧ matrix p n T a (f j) = atom p n a := by
  rcases le_total (a:ℝ) (n*p) with hx|hx
  · refine ⟨fun j => a+j,fun i _ j _ he => Nat.add_left_cancel he,?_⟩
    intro j hj
    have ht := mem_range.mp hj
    have hy := h.forward hx j ht
    have hh : Near T a (a+j) := by unfold Near; omega
    exact ⟨hy.1,hh,by rw [matrix,ite_eq_left hh,min_eq_left hy.2]⟩
  have hs : T ≤ a := by exact_mod_cast (h.space.1.trans hx)
  refine ⟨fun j => a-j,?_,?_⟩
  · intro i hi j hj he
    change a-i = a-j at he
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  intro j hj
  have ht := mem_range.mp hj
  have hy := h.backward hx ha j ht
  have hh : Near T a (a-j) := by unfold Near; omega
  exact ⟨(Nat.sub_le _ _).trans ha,hh,by rw [matrix,ite_eq_left hh,min_eq_left hy.2]⟩

end

end Collatz.NearbyTotals
