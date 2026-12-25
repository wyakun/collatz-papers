module

public import Collatz.Moment.Frequency

/-!
# Reserving a power saving from a lower bound on every cost
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {K : Type*} {A C X L b μ : ℝ}

lemma charge_split {t : ℝ} (ht : 0 ≤ t) (hx : 0 < X)
    (hc : Real.log X ≤ C*t) (ha : 0 ≤ A) (hb : μ+C*A ≤ b) :
    Real.exp (-b*t) ≤ X^(-A) * Real.exp (-μ*t) := by
  rw [Real.rpow_def_of_pos hx,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_right hb ht]

lemma reserve (B : Finset K) (c : K → ℝ) (hx : 0 < X) (ha : 0 ≤ A)
    (hb : μ+C*A ≤ b) (hc : ∀ k ∈ B, 0 ≤ c k ∧ Real.log X ≤ C*c k)
    (hl : ∑ k ∈ B, Real.exp (-μ*c k) ≤ L) :
    ∑ k ∈ B, Real.exp (-b*c k) ≤ X^(-A) * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hx.le (-A)))
  rw [mul_sum]
  exact sum_le_sum fun k hk => charge_split (hc k hk).1 hx (hc k hk).2 ha hb

/-- Assign a separate codebook to each deterministic word. -/
lemma code_sum {D : Type*} (B : Finset K) (book : Finset D) (e : K → D)
    (c : K → ℝ) (price : D → ℝ)
    (hin : ∀ k ∈ B, e k ∈ book) (hi : Set.InjOn e B)
    (he : ∀ k ∈ B, price (e k) = c k)
    (hl : ∑ d ∈ book, Real.exp (-μ*price d) ≤ L) :
    ∑ k ∈ B, Real.exp (-μ*c k) ≤ L := by
  classical
  exact le_trans (sum_le_sum_of_injOn e hi (image_subset_iff.mpr hin)
    (fun k hk => by rw [he k hk]) (fun _ _ _ => (Real.exp_pos _).le)) hl

end

end Collatz.Moment
