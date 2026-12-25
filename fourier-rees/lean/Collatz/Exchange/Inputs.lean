module

public import Collatz.Exchange.SegmentBound

/-!
# The two record estimates left to prove
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Collatz.Subspace

/-- Record data at one word. Equal records must determine all the
internal carries through H starting positions. The length charge is
needed only for a nonzero carry in the latter half. -/
def Code (g : Grid) (H : ℕ) (J : ℤ → ℝ) (C : ℝ) :=
  ∃ (book : Finset ℕ) (label : ℤ → ℕ) (cost : ℕ → ℝ),
    (∀ k, label k ∈ book) ∧
    (∀ k k', label k = label k' → g.Same (H-1) k k') ∧
    (∀ k, 0 ≤ J k ∧ cost (label k) = J k) ∧
    (∀ k j, H/2 ≤ j → j+1 < H → g.carry k j ≠ 0 →
       log (((H/2:ℕ):ℝ)+2) ≤ C*J k) ∧
    ∑ d ∈ book, exp (-C*cost d) ≤ C

/-- Compact-density input. The cost includes half the coefficient in
the exponential moment. No separation or sum over frequencies is
assumed. All estimates are for independent letters. -/
def Compact : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β →
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ D : ℕ in atTop, ∀ p : ℝ, α ≤ p → p ≤ 1-α →
      ∀ h e b : ℕ, ∃ J : ℤ → Bits (2*D) → ℝ, Discount p β h e D b J C ∧
        ∀ x, Admissible p D b x →
          Code (grid (b+h) e x) (D/3) (fun k => J k x) C

def sparseCost (a p : ℝ) (h e D b : ℕ) (k : ℤ) (w : Bits (2*D)) :=
  a * p * RunCost.cost (decision (b+h) e k w) (D/3)

/-- Sparse-density input. The cost here is the explicit sum over
completed runs. One scalar bound is used for all internal blocks
of a segment, even at arbitrarily small positive density. -/
def Sparse : Prop :=
  ∀ β : ℝ, 0 < β → ∃ α a C : ℝ, 0 < α ∧ 0 < a ∧ 2 ≤ C ∧
    ∀ p : ℝ, 0 < p → p ≤ α → ∀ h e D b : ℕ, 1 ≤ D →
      Discount p (β*p) h e D b (sparseCost a p h e D b) C

end

end Collatz.Exchange
