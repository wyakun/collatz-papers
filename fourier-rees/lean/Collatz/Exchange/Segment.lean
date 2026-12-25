module

public import Collatz.Exchange.Agreement

/-!
# Reduction of the prescribed-total sum to independent segment moments
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Matching Fourier

variable {n s r F h l : ℕ} {p γ L : ℝ}

lemma positive_eq (hs : 0 < s) (hn : s ≤ n+1) (h l F r : ℕ) (γ : ℝ) :
    positive hs hn (selection n r (piece n)) h l F δ γ =
      ∑ k ∈ band F, Conditioning.fixed (s-1) (actual γ h l r k (n := n)) := by
  cases s with
  | zero => omega
  | succ m =>
    unfold positive
    apply sum_congr rfl
    intro k _
    rw [charge,Opportunities.by_total hs hn]
    rfl

def MomentBound (p γ : ℝ) (r h e D b : ℕ) (B : Finset ℤ) (L : ℝ) :=
  ∑ k ∈ B, (E p (weight p γ h e D b k))^(r:ℝ) ≤ L

/-- Reduction on the actual space of words and with the actual matching.
There is no restriction on the size of n relative to s from above. -/
theorem positive_bound (hw : Row p n s) (hs : 2*2^(r+1) ≤ s)
    (hr : 0 < r) (hγ : 0 < γ)
    (hm : ∀ i < r, ∀ b ≤ s, MomentBound p γ r h ((piece n i).start+l+2)
      (level n i) b (band F) L) :
    positive (show 0 < s by linarith [hw.large]) (hw.size.trans (Nat.le_succ _))
      (selection n r (piece n)) h l F δ γ ≤ price s r (band F) L := by
  rw [positive_eq]
  apply aggregate hw hs hr (f := amounts p γ h l)
  · exact fun k c b w => (weight_unit hγ k w).1
  · intro k w
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))⟩
  · exact fun k _ h₁ h₂ => (factor h₁ h₂ _ _ _ k).le
  exact hm

end

end Collatz.Exchange
