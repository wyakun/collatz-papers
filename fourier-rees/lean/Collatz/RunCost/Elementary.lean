module

public import Collatz.RunCost.Segment

/-!
# The deterministic record bound in the sparse regime
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

open Subspace Moment

variable {g : Grid} {n H t m : ℕ} {δ r : ℝ} {B : Finset ℤ}

theorem Enough.active (he : Enough g B t n) {k : ℤ} (hk : k ∈ B) :
    ∃ j, t ≤ j ∧ j+1 < n ∧ g.carry k j ≠ 0 := by
  by_contra! h
  apply (he.1 k hk).1
  exact he.separate hk (Or.inr rfl) fun j hj hj' =>
    (h j hj hj').trans (zero_carry g j).symm

/-- All short-record estimates from the two elementary size tests on
the grid. No bound is required on its starting inverse exponent. -/
theorem short_record (hs : Short g n) (hδ : δ < 1/18)
    (he : Enough g B t n) (hr : 12 ≤ r) :
    (∀ k ∈ B, Real.log ((t:ℝ)+2) ≤ cost (whiteAt g δ k) n) ∧
    ∑ k ∈ B, Real.exp (-r*cost (whiteAt g δ k) n) ≤ 2 :=
  block B (whiteAt g δ) g.carry (fun k _ => hs.valid hδ k)
    (fun _ hk _ hl => he.separate hk (Or.inl hl)) (fun _ hk => he.active hk) hr

theorem shifted_record (hs : Short g H) (hm : m+n ≤ H) (hδ : δ < 1/18)
    (he : Enough (segment g m) B t n) (hr : 12 ≤ r) :
    (∀ k ∈ B, Real.log ((t:ℝ)+2) ≤ cost (shift (whiteAt g δ k) m) n) ∧
    ∑ k ∈ B, Real.exp (-r*cost (shift (whiteAt g δ k) m) n) ≤ 2 :=
  by simpa only [segment_white] using short_record (hs.segment hm) hδ he hr

end

end Collatz.RunCost
