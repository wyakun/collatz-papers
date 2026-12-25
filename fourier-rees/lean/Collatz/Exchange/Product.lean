module

public import Collatz.Exchange.Counts

/-!
# Averaging on the original fixed-total space
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

variable {n r s : ℕ} {p L : ℝ} {f : ℤ → Weights} {B : Finset ℤ}

lemma compare_row (h : Row p n s) (g G : Bits n → ℝ) (hg : ∀ w, 0 ≤ g w)
    (hG : ∀ w, 0 ≤ G w) (he : ∀ w, count w + 1 = s → g w ≤ G w) :
    Conditioning.fixed (s-1) g ≤ 4*(s:ℝ) * E p G := by
  have hs := h.large
  have hr : s-1 ≤ n := (Nat.sub_le s _).trans h.size
  have hn : 0 ≤ Conditioning.fixed (s-1) g := by
    refine div_nonneg (sum_nonneg fun w _ => ?_) (by positivity)
    split
    · exact hg w
    exact le_rfl
  have hm : (n:ℝ)*p = ((s-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,mul_comm]
    linarith [h.mean]
  have hu := Opportunities.mean_mass h.bias hm hr
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,sub_add_cancel] at hu
  apply (le_mul_of_one_le_left hn hu).trans
  rw [mul_assoc,Conditioning.conditional p hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply E_mono h.bias
  intro w
  split
  next hw => exact he w (by omega)
  exact hG w

def price (s r : ℕ) (B : Finset ℤ) (L : ℝ) :=
  4*(s:ℝ)*((s+1:ℝ)*L + B.card * discarded r s)

theorem aggregate (h : Row p n s) (hs : 2*2^(r+1) ≤ s) (hr : 0 < r)
    (hf : ∀ k c b w, 0 ≤ f k c b w) (g : ℤ → Bits n → ℝ)
    (hg : ∀ k w, 0 ≤ g k w ∧ g k w ≤ 1)
    (he : ∀ k w, count w + 1 = s → Good p s r w →
      g k w ≤ productWeight (f k) s (piece n) r w)
    (hm : ∀ i < r, ∀ b ≤ s, ∑ k ∈ B, (E p (f k (piece n i) b))^(r:ℝ) ≤ L) :
    ∑ k ∈ B, Conditioning.fixed (s-1) (g k) ≤ price s r B L := by
  let G := fun k (w : Bits n) => productWeight (f k) s (piece n) r w + alerts p s r w
  have h₁ (k : ℤ) : Conditioning.fixed (s-1) (g k) ≤ 4*(s:ℝ) * E p (G k) := by
    have hp (w : Bits n) := productWeight_nn (hf k) s (piece n) r w
    refine compare_row h _ _ (fun w => (hg k w).1)
      (fun w => add_nonneg (hp w) (alerts_nn _ _ _ _)) ?_
    intro w hw
    by_cases ha : Good p s r w
    · exact le_add_of_le_of_nonneg (he k w hw ha) (alerts_nn _ _ _ _)
    exact le_add_of_nonneg_of_le (hp w) ((hg k w).2.trans (alerts_bad h hs ha))
  apply (sum_le_sum (s := B) (fun k _ => h₁ k)).trans
  simp only [G,← mul_sum,E_add,sum_add_distrib,sum_const,nsmul_eq_mul,price]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (many_segments h.bias hf (pieces n r) hr hm)
      (mul_le_mul_of_nonneg_left (alerts_mean h r) (Nat.cast_nonneg _))) (by positivity)

end

end Collatz.Exchange
