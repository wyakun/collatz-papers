module

public import Collatz.Exchange.Iteration

/-!
# One polynomial factor for all the entering counts
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

variable {n r s : ℕ} {p L : ℝ} {f : ℤ → Weights} {B : Finset ℤ} {c : Cut}

/-- The worst count can vary with frequency. We sum over counts only
after taking the rth power. This costs a single factor of s+1. -/
theorem envelope_moment (hp : Bias p) (hf : ∀ k c b w, 0 ≤ f k c b w)
    (h : ∀ b ≤ s, ∑ k ∈ B, (E p (f k c b))^(r:ℝ) ≤ L) :
    ∑ k ∈ B, (envelope p (f k) s c)^(r:ℝ) ≤ (s+1:ℝ)*L := by
  calc
    _ ≤ ∑ k ∈ B, ∑ b ∈ states s, (E p (f k c b))^(r:ℝ) := by
      apply sum_le_sum
      intro k _
      obtain ⟨b,hb,he⟩ := envelope_attained p (f k) s c
      rw [he]
      exact single_le_sum (f := fun b => (E p (f k c b))^(r:ℝ))
        (fun b _ => rpow_nonneg (Conditioning.E_nonneg hp (hf k c b)) _) hb
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (fun b hb => h b (Nat.le_of_lt_succ (mem_range.mp hb)))).trans_eq
        (by simp)

theorem many_segments (hp : Bias p) (hf : ∀ k c b w, 0 ≤ f k c b w)
    {C : ℕ → Cut} (hc : Spaced n r C) (hr : 0 < r)
    (h : ∀ i < r, ∀ b ≤ s, ∑ k ∈ B, (E p (f k (C i) b))^(r:ℝ) ≤ L) :
    ∑ k ∈ B, E p (fun w : Bits n => productWeight (f k) s C r w) ≤ (s+1:ℝ)*L := by
  apply (sum_le_sum (fun k _ => iterate hp (hf k) hc s)).trans
  apply Moment.frequency_product (range r) B (nonempty_range_iff.mpr hr.ne')
    (fun i k => envelope p (f k) s (C i))
    (fun _ _ k _ => envelope_nn hp (hf k) _ _)
  intro i hi
  rw [card_range]
  exact envelope_moment hp hf (h i (mem_range.mp hi))

end

end Collatz.Exchange
