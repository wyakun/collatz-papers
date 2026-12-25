module

public import Collatz.Sliding.Cropping

/-!
# All admissible starts and their two indicators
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

variable {p : ℝ} {N D K s : ℕ}

def starts (p : ℝ) (K D : ℕ) := (range D).filter (fun s => s+size p K ≤ D)

lemma starts_iff : s ∈ starts p K D ↔ s+size p K ≤ D := by
  have := size_pos p K
  simp only [starts,mem_filter,mem_range]
  omega

def hit (K u e : ℕ) (k : ℤ) (x : Bits N) (m : ℕ) :=
  Bad K (u-ones x (2*m)) (e+2*m) k (takeAt K m x)

def finds (K u e : ℕ) (k : ℤ) (x : Bits N) (m : ℕ) :=
  Good K (u-ones x (2*m)) (e+2*m) k (takeAt K m x)

def total (p : ℝ) (K D : ℕ) (f : ℕ → Prop) :=
  ∑ s ∈ starts p K D, score (f (s+smooth p K))

def average (p : ℝ) (K D u e : ℕ) (k : ℤ) (x : Bits N) :=
  (∑ s ∈ starts p K D, test p K u e k s x) / size p K

lemma average_eq (p : ℝ) (K D u e : ℕ) (k : ℤ) (x : Bits N) :
    average p K D u e k x =
      (bonus*total p K D (hit K u e k x) - rate K*total p K D (finds K u e k x)) /
        size p K := by
  rw [average,total,total,mul_sum,mul_sum,← sum_sub_distrib]
  rfl

theorem moment (hp : Bias p) (hp' : p ≤ 1/2)
    (K D u e : ℕ) (k : ℤ) (hn : 2*D ≤ N) :
    E p (fun x : Bits N => exp (average p K D u e k x)) ≤ 1 :=
  windows hp hp' u e k (starts p K D) fun _ hs =>
    le_trans (Nat.mul_le_mul_left _ (starts_iff.mp hs)) hn

end

end Collatz.Sliding
