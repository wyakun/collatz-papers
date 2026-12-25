module

public import Collatz.Watch.Scales

/-!
# Complete radii and the unfinished last piece
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {n : ℕ} {β a : ℝ} {D H u e : ℕ} {k : ℤ}

lemma ranges (f : Bits n → ℝ) (u e H : ℕ) (k : ℤ) (x : Bits n) :
    ∑ r ∈ range (2*H), atRadius r f u e H k x =
      if cut (grid u e x) k H < 2*H then f x else 0 := by
  simp only [atRadius,sum_ite_eq,mem_range]

lemma range_initial (β a : ℝ) (u e H : ℕ) (k : ℤ) (x : Bits n) :
    (∑ r ∈ range (2*H), atRadius r
      (fun z => initial β a H k (grid u e z)) u e H k x) =
      initial β a H k (grid u e x) := by
  rw [ranges]
  unfold initial
  split <;> rfl

lemma range_whole (hb : 0 < β) (a : ℝ) (u e D H : ℕ) (k : ℤ) (x : Bits n) :
    whole β a D H k (grid u e x) ≤ 1 + ∑ r ∈ range (2*H), atRadius r
      (fun z => whole β a D H k (grid u e z)) u e H k x := by
  rw [ranges]
  split
  · linarith
  next he =>
    rw [whole,free (le_of_not_gt he),mul_zero,add_zero,add_zero]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

/-- An estimate for the first piece only, without any earlier
history or later restrictions. -/
def InitialBound (p β a c : ℝ) :=
  ∀ H D, 3*H ≤ D → ∀ n, 2*D ≤ n → ∀ u e k,
    E p (fun z : Bits n => initial β a H k (grid u e z)) ≤ c

end

end Collatz.Watch
