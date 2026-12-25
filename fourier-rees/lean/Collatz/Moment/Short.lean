module

public import Collatz.Moment.Power

/-!
# Many short blocks with no exponential loss in their number
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {J K I : Type*} {A C X L b μ r a : ℝ}

/-- The number of subdivisions can grow without changing L. One
long record pays for the sum of costs of the restarted records. -/
theorem many_blocks (D : Finset J) (hd : D.Nonempty) (B : Finset K)
    (c : K → ℝ) (t : J → K → ℝ) (hx : 0 < X) (ha : 0 ≤ A) (hb : 0 ≤ b)
    (hr : μ+C*A ≤ D.card*b) (ht : ∀ k ∈ B, ∑ j ∈ D, t j k ≤ c k)
    (hc : ∀ j ∈ D, ∀ k ∈ B, 0 ≤ t j k ∧ Real.log X ≤ C*t j k)
    (hl : ∀ j ∈ D, ∑ k ∈ B, Real.exp (-μ*t j k) ≤ L) :
    ∑ k ∈ B, Real.exp (-b*c k) ≤ X^(-A) * L := by
  let f := fun j k => Real.exp (-b*t j k)
  trans ∑ k ∈ B, ∏ j ∈ D, f j k
  · apply sum_le_sum
    intro k hk
    unfold f
    rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (ht k hk) (neg_nonpos.mpr hb)
  apply frequency_product D B hd f (fun _ _ _ _ => (Real.exp_pos _).le)
  intro j hj
  refine le_trans ?_ (reserve B (t j) hx ha hr (hc j hj) (hl j hj))
  exact le_of_eq (sum_congr rfl fun k _ => by
    unfold f
    rw [← Real.exp_mul]
    congr 1
    ring)

theorem local_moment (P : Sample I) (B : Finset K) (D : Finset J) (hd : D.Nonempty)
    (z : K → ℝ) (f c : K → I → ℝ) (t : J → K → I → ℝ)
    {U : ℝ} (hr : 1 ≤ r) (hU : 0 ≤ U) (ha : 0 ≤ a)
    (hz : ∀ k ∈ B, 0 ≤ z k ∧ z k ≤ P.mean (f k))
    (hf : ∀ k ∈ B, ∀ i ∈ P.labels, 0 ≤ f k i ∧ f k i ≤ 1)
    (hp : ∀ k ∈ B, P.mean (fun i => f k i * Real.exp (a*c k i)) ≤ U)
    (hx : 0 < X) (hA : 0 ≤ A) (hb : μ+C*A ≤ D.card*((r-1)*a))
    (ht : ∀ i ∈ P.labels, ∀ k ∈ B, ∑ j ∈ D, t j k i ≤ c k i)
    (hc : ∀ i ∈ P.labels, ∀ j ∈ D, ∀ k ∈ B,
      0 ≤ t j k i ∧ Real.log X ≤ C*t j k i)
    (hl : ∀ i ∈ P.labels, ∀ j ∈ D, ∑ k ∈ B, Real.exp (-μ*t j k i) ≤ L) :
    ∑ k ∈ B, z k^r ≤ U^(r-1)*(X^(-A)*L) := by
  apply sum_moment P B z f (fun k i => a*c k i) hr hU hz hf hp
  intro i hi
  refine le_trans ?_ (many_blocks D hd B (fun k => c k i) (fun j k => t j k i) hx hA
    (mul_nonneg (sub_nonneg.mpr hr) ha) hb (ht i hi) (hc i hi) (hl i hi))
  exact le_of_eq (sum_congr rfl fun k _ => by congr 1; ring)

end

end Collatz.Moment
