module

public import Collatz.NearbyTotals.Tilt
public import Collatz.Opportunities.Convexity

/-!
# Iteration on disjoint windows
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

variable {p : ℝ} {K N : ℕ}

lemma step (hp : Bias p) (hp' : p ≤ 1/2) (u e : ℕ) (k : ℤ) (t : ℕ)
    (T : Finset ℕ) (x : Bits (2*t)) (hn : 2*size p K ≤ N)
    (he : ∀ s ∈ T, s+size p K ≤ t) (ht : t ∉ T) :
    E p (fun y : Bits N => exp (∑ s ∈ insert t T, test p K u e k s (Fin.append x y))) ≤
      exp (∑ s ∈ T, test p K u e k s x) := by
  have ee (y : Bits N) :
      exp (∑ s ∈ insert t T, test p K u e k s (Fin.append x y)) =
      exp (∑ s ∈ T, test p K u e k s x) *
      exp (test p K u e k t (Fin.append x y)) := by
    rw [sum_insert ht,add_comm,Real.exp_add]
    congr 2
    exact sum_congr rfl fun s hs => test_prefix K u e k s x y (Nat.mul_le_mul_left 2 (he s hs))
  simp_rw [ee]
  rw [E_mul]
  exact mul_le_of_le_one_right (exp_pos _).le (conditional hp hp' hn u e k t x)

theorem spaced (hp : Bias p) (hp' : p ≤ 1/2) (u e : ℕ) (k : ℤ) (r : ℕ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, 2*(t+size p K) ≤ N ∧ t % size p K = r) :
    E p (fun x : Bits N => exp (∑ t ∈ T, test p K u e k t x)) ≤ 1 := by
  induction T using Finset.induction_on_max generalizing N with
  | empty => simp
  | insert t T ht ih =>
    obtain ⟨hn,hr⟩ := hT t (mem_insert_self _ _)
    have hh : ∀ s ∈ T, s+size p K ≤ t ∧ s % size p K = r := by
      intro s hs
      have hu := (hT s (mem_insert_of_mem hs)).2
      exact ⟨Opportunities.space hu hr (ht s hs),hu⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*t ≤ N)
    rw [E_append]
    refine le_trans ?_ (ih (N:=2*t) (fun s hs =>
      ⟨Nat.mul_le_mul_left 2 (hh s hs).1,(hh s hs).2⟩))
    exact E_mono hp fun x => step hp hp' u e k t T x (by omega)
      (fun s hs => (hh s hs).1) (fun h => (lt_irrefl _) (ht t h))

end

end Collatz.NearbyTotals
