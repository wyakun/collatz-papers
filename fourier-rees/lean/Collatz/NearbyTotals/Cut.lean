module

public import Collatz.NearbyTotals.Bias
public import Collatz.Opportunities.Windows

/-!
# Cutting a local test out of a word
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

open Opportunities (crop crop_right crop_self crop_left)

variable {K N n : ℕ} {p : ℝ}

def length (K : ℕ) := tail K + span K + K

def takeAt (K t : ℕ) (x : Bits N) := crop (2*length K) x (2*t)

def localValue (K u e : ℕ) (k : ℤ) (t : ℕ) (x : Bits N) :=
  value K (u-ones x (2*t)) (e+2*t) k (takeAt K t x)

lemma local_prefix (K u e : ℕ) (k : ℤ) (t : ℕ)
    (x : Bits n) (y : Bits N) (ht : 2*(t+length K) ≤ n) :
    localValue K u e k t (Fin.append x y) = localValue K u e k t x := by
  rw [localValue,localValue,takeAt,takeAt,
    ones_append_left x y (by omega : 2*t ≤ n),crop_left x y (by omega)]

lemma crop_next {d j m : ℕ} (x : Bits m) (y : Bits N) (h : j+d ≤ N) :
    crop d (Fin.append x y) (m+j) = crop d y j := by
  funext i
  have hi : j+i.val < N := by omega
  change Opportunities.letter (Fin.append x y) (m+j+i.val) = Opportunities.letter y (j+i.val)
  rw [Nat.add_assoc,Opportunities.letter,dite_eq_left (by omega : m+(j+i.val) < m+N),
    Opportunities.letter,dite_eq_left hi]
  exact Fin.append_right x y (⟨j+i,hi⟩ : Fin N)

lemma local_suffix (K u e : ℕ) (k : ℤ) (s t : ℕ)
    (x : Bits (2*s)) (y : Bits N) (ht : 2*(t+length K) ≤ N) :
    localValue K u e k (s+t) (Fin.append x y) =
      localValue K (u-count x) (e+2*s) k t y := by
  rw [localValue,localValue,takeAt,takeAt,mul_add,
    Watch.ones_after,← Nat.sub_sub,← Nat.add_assoc,crop_next _ _ (by omega)]

end

end Collatz.NearbyTotals
