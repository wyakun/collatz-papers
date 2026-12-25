module

public import Collatz.NearbyTotals.Cut

/-!
# The conditional moment at an arbitrary start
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

open Opportunities (crop crop_right)

variable {K N : ℕ} {p : ℝ}

lemma size_eq (p : ℝ) (K : ℕ) : size p K = smooth p K + length K := by
  unfold size length
  omega

theorem initial (hp : Bias p) (hp' : p ≤ 1/2)
    (hn : 2*size p K ≤ N) (u e : ℕ) (k : ℤ) :
    E p (fun x : Bits N => exp (localValue K u e k (smooth p K) x)) ≤ 1 := by
  rw [size_eq] at hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*smooth p K ≤ N)
  rw [E_append,E_swap]
  refine le_trans ?_ (E_const (n:=l) p 1).le
  apply E_mono hp
  intro y
  have hl : 2 * length K ≤ l := by omega
  refine le_trans ?_ (moment (room hp hp' K) le_rfl u (e+2*smooth p K) k
    (crop (2*length K) y 0))
  apply le_of_eq
  apply E_congr
  intro x
  rw [localValue,takeAt,ones_append_left _ _ le_rfl,crop_right _ _ hl]
  rfl

def test (p : ℝ) (K u e : ℕ) (k : ℤ) (s : ℕ) (x : Bits N) :=
  localValue K u e k (s+smooth p K) x

lemma test_prefix {n : ℕ} (K u e : ℕ) (k : ℤ) (s : ℕ)
    (x : Bits n) (y : Bits N) (hs : 2*(s+size p K) ≤ n) :
    test p K u e k s (Fin.append x y) = test p K u e k s x := by
  rw [size_eq,← Nat.add_assoc] at hs
  exact local_prefix K u e k _ _ _ hs

theorem conditional (hp : Bias p) (hp' : p ≤ 1/2)
    (hn : 2*size p K ≤ N) (u e : ℕ) (k : ℤ) (s : ℕ) (x : Bits (2*s)) :
    E p (fun y : Bits N => exp (test p K u e k s (Fin.append x y))) ≤ 1 := by
  refine le_trans ?_ (initial hp hp' hn (u-count x) (e+2*s) k)
  rw [size_eq] at hn
  exact (E_congr p fun y => congrArg exp (local_suffix K u e k s _ x y hn)).le

end

end Collatz.NearbyTotals
