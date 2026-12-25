module

public import Collatz.Opportunities.Contraction

/-!
# The telescoping potential and the full exponential estimate
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

variable {m t s a b : ℕ} {p r γ d c : ℝ}

def pot (s : ℕ) (w : Bits m) (t : ℕ) := x (s-ones w t) (t+1)

def whiteCount (s : ℕ) (w : Bits m) :=
  ∑ t ∈ range (m-29), prize (s-ones w t) (t+1) (crop 30 w t)

def windowsWon (a b s : ℕ) (w z : Bits m) :=
  ∑ t ∈ range (m-29), look (mark a b) s t w z

lemma telescope (s : ℕ) (w : Bits m) (t : ℕ) (ht : t < m) (e : ℝ) :
    changeAt e (s-ones w t) (t+1) (crop 30 w t) = e * (pot s w (t+1) - pot s w t) := by
  rw [changeAt,crop_letter _ _ (by decide : 0 < 30),Nat.add_zero,Nat.sub_sub,
    ← add_one w ht]
  rfl

lemma scores (a b s : ℕ) (w z : Bits m) (γ e c : ℝ) :
    (∑ t ∈ range (m-29), look (score a b γ e c) s t w z) =
    e*(pot s w (m-29) - pot s w 0) + c*whiteCount s w - 2*γ*windowsWon a b s w z := by
  rw [← sum_range_sub (f := pot s w),whiteCount,windowsWon,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  rw [look,score,telescope s w t ((mem_range.mp ht).trans_le (Nat.sub_le _ _))]
  rfl

lemma pot_cost (s : ℕ) (w : Bits m) (t : ℕ) {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/16) :
    -1 ≤ e*(pot s w t - pot s w 0) := by
  have h₁ : 0 ≤ pot s w t := (x_bounds _ _).1
  have h₂ : pot s w 0 ≤ 1/2 := (x_bounds _ _).2
  nlinarith

/-- The exponential tilt is simultaneous in the white and marked counts.
There is no upper bound on the length relative to the number of ones. -/
theorem Budget.all_starts (h : Budget r γ d c) (hp : Bias p) (hr : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) (m s : ℕ) :
    pair p (fun w z : Bits m => exp ((-1 + c * whiteCount s w -
      2*γ*windowsWon a b s w z) / 30)) ≤ 1 := by
  have hl := h.local_bound hp hr hab
  have hv : ∀ t ∈ range (m-29), t+30 ≤ m := by
    intro t ht
    have := mem_range.mp ht
    omega
  apply le_trans _ (hl.windows hp (by decide) s _ hv)
  apply pair_mono hp
  intro w z
  rw [scores]
  norm_num only [Nat.cast_ofNat]
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (sub_le_sub (add_le_add
    (pot_cost _ _ _ (h.bounded hp).1 (h.bounded hp).2) le_rfl) le_rfl) (by norm_num)

end

end Collatz.Opportunities
