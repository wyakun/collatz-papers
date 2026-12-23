module

public import Collatz.Reversal.Bound

/-!
# The initial error estimate, uniform in the barrier
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

variable {q u : ℝ} {d b z t : ℕ}

lemma triangle {h a g : ℝ} (hq : Bias q) (hl : q < slope) (u : ℝ)
    (ha : a ≤ h) (hh : 0 ≤ h) :
    |a-g*psi q u| ≤ |h-g| + ((h-a) + h*price q u) := by
  have hp := psi_bounds hq u
  have h₁ := mul_le_mul_of_nonneg_left (psi_loss hq hl u) hh
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (h-g)) hp.1
  have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs (h-g)) hp.1
  have h₄ := mul_le_of_le_one_right (abs_nonneg (h-g)) hp.2
  have h₅ := mul_le_of_le_one_right hh hp.2
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hh (price_pos q u).le]

lemma kept_compare (hq : Bias q) (u : ℝ) (d b z t k : ℕ) :
    0 ≤ keptMass q d b (Fluctuations.target z) t k ∧
      passedMass q u d b z t k ≤ keptMass q d b (Fluctuations.target z) t k := by
  unfold keptMass passedMass
  split
  · exact ⟨hit_nonneg hq _ _,cross_bound hq _ _ _⟩
  exact ⟨le_rfl,le_rfl⟩

theorem start_error (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    (ht : bar t+b ≤ t) (he : Summable (expected q d t)) (u : ℝ) (z : ℕ) :
    distanceSum q u d b z t ≤
      (∑' k, |keptMass q d b (Fluctuations.target z) t k - expected q d t k|) +
        2*(1/(1-q))*price q u := by
  have hh := kept_sum q d b z t
  have hg := (hh.sub he).abs
  have hm := hh.sub (passed_sum q u d b z t)
  have hu := hh.mul_right (price q u)
  have h := (error_sum he u b z).tsum_le_tsum (fun k =>
    triangle hq hl u (kept_compare hq u d b z t k).2 (kept_compare hq u d b z t k).1)
    (hg.add (hm.add hu))
  apply h.trans
  rw [hg.tsum_add (hm.add hu),hm.tsum_add hu,tsum_mul_right]
  have h₁ := loss_layers hq hl hd ht u z
  have h₂ := mul_le_mul_of_nonneg_right (kept_total hq hd ht z) (price_pos q u).le
  linarith only [h₁,h₂]

end

end Collatz.Reversal
