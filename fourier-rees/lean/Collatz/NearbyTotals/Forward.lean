module

public import Collatz.NearbyTotals.Ratios

/-!
# A full interval of comparable atoms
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

variable {p : ℝ} {n T a : ℕ}

theorem Room.forward (h : Room p n T) (ha : (a:ℝ) ≤ n*p) (j : ℕ) (hj : j < T) :
    a+j ≤ n ∧ atom p n a ≤ 2*atom p n (a+j) := by
  have hj' : (j:ℝ) < T := by exact_mod_cast hj
  have hs := h.space
  refine ⟨by exact_mod_cast (show (a:ℝ) + j ≤ n by linarith),?_⟩
  have ht (i : ℕ) (hi : i < T) :
      (2*(T:ℝ)-1)*atom p n (a+i) ≤ 2*T*atom p n (a+(i+1)) := by
    rw [← Nat.add_assoc]
    apply h.up
    have he : (i:ℝ)+1 ≤ T := by exact_mod_cast (show i+1 ≤ T from hi)
    rw [Nat.cast_add]
    linarith
  exact walk T (fun i => atom p n (a+i)) h.size (atom_nonneg h.bias _ _) ht hj.le

theorem Room.backward (h : Room p n T) (ha : n*p ≤ (a:ℝ)) (ha' : a ≤ n)
    (j : ℕ) (hj : j < T) : T ≤ a ∧ atom p n a ≤ 2*atom p n (a-j) := by
  have hs : T ≤ a := by exact_mod_cast (h.space.1.trans ha)
  refine ⟨hs,?_⟩
  have ht (i : ℕ) (hi : i < T) :
      (2*(T:ℝ)-1)*atom p n (a-i) ≤ 2*T*atom p n (a-(i+1)) := by
    rw [show a-i=a-(i+1)+1 by omega]
    apply h.down _ (by omega)
    have he : (a:ℝ) ≤ ((a-(i+1):ℕ):ℝ)+T := by exact_mod_cast (show a ≤ a-(i+1)+T by omega)
    exact ha.trans he
  exact walk T (fun i => atom p n (a-i)) h.size (atom_nonneg h.bias _ _) ht hj.le

end

end Collatz.NearbyTotals
