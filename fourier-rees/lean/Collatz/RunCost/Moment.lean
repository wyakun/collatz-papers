module

public import Collatz.RunCost.Elementary

/-!
# From one cost on an entire segment to many shorter records
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

open Subspace Moment Fourier

variable {I : Type*} {q L H t : ℕ} {δ r a U A : ℝ}

/-- The moment bound on one segment, with all its internal short
blocks. Its remaining probabilistic input is a single exponential
moment of the cost of the whole initial part. -/
theorem segment_moment (P : Sample I) (B : Finset ℤ)
    (g : I → Grid) (f : ℤ → I → ℝ) (hδ : δ < 1/18)
    (hq : 0 < q) (hL : q*L ≤ H)
    (hs : ∀ i ∈ P.labels, Short (g i) H)
    (he : ∀ i ∈ P.labels, ∀ j < q, Enough (segment (g i) (j*L)) B t L)
    (hr : 1 ≤ r) (hU : 0 ≤ U) (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : 12+A ≤ q*((r-1)*a))
    (hf : ∀ k ∈ B, ∀ i ∈ P.labels, 0 ≤ f k i ∧ f k i ≤ 1)
    (hp : ∀ k ∈ B, P.mean (fun i =>
      f k i * Real.exp (a*cost (whiteAt (g i) δ k) H)) ≤ U) :
    ∑ k ∈ B, (P.mean (f k))^r ≤ U^(r-1)*(((t:ℝ)+2)^(-A)*2) := by
  have hd : (range q).Nonempty := ⟨0,mem_range.mpr hq⟩
  have hx (j : ℕ) (hj : j < q) : j*L+L ≤ H := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L hj).trans hL
  refine local_moment (μ := 12) (C := 1) P B (range q) hd (fun k => P.mean (f k)) f
    (fun k i => cost (whiteAt (g i) δ k) H)
    (fun j k i => cost (shift (whiteAt (g i) δ k) (j*L)) L)
    hr hU ha ?_ hf hp (by positivity) hA ?_ ?_ ?_ ?_
  · exact fun k hk => ⟨mean_nonneg _ _ (fun i hi => (hf k hk i hi).1),le_rfl⟩
  · simpa only [one_mul,card_range] using hb
  · exact fun _ _ _ _ => budget _ hL
  · intro i hi j hj k hk
    rw [one_mul]
    have hj' := mem_range.mp hj
    exact ⟨nonneg _ _,(shifted_record (hs i hi) (hx j hj') hδ
      (he i hi j hj') le_rfl).1 k hk⟩
  intro i hi j hj
  have hj' := mem_range.mp hj
  exact (shifted_record (hs i hi) (hx j hj') hδ (he i hi j hj') le_rfl).2

end

end Collatz.RunCost
