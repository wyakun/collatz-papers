module

public import Collatz.Reversal.Tail

/-!
# Transferring the joint estimate to distinct lengths
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

def passedMass (q u : ℝ) (d b z t k : ℕ) :=
  if k < stop d t then crossFree q u (Fluctuations.target z t) (t-d*k-b) else 0

def distanceSum (q u : ℝ) (d b z t : ℕ) :=
  ∑' k, |passedMass q u d b z t k - expected q d t k*psi q u|

variable {q : ℝ} {d b z t : ℕ}

lemma passed_sum (q u : ℝ) (d b z t : ℕ) :
    Summable (passedMass q u d b z t) := by
  apply summable_of_ne_finset_zero (s := range (stop d t))
  intro k hk
  simp [passedMass,mt mem_range.mpr hk]

lemma kept_sum (q : ℝ) (d b z t : ℕ) :
    Summable (keptMass q d b (Fluctuations.target z) t) := by
  apply summable_of_ne_finset_zero (s := range (stop d t))
  intro k hk
  simp [keptMass,mt mem_range.mpr hk]

lemma expected_sum (hq : Bias q) (hl : q < slope) (hd : 0 < d) :
    ∀ᶠ t in atTop, Summable (expected q d t) := by
  filter_upwards [(fine hq hl hd).grows.eventually (eventually_ge_atTop 1)] with t ht
  exact (gaussian_sum ht _).mul_left _

lemma error_sum (he : Summable (expected q d t)) (u : ℝ) (b z : ℕ) :
    Summable (fun k => |passedMass q u d b z t k - expected q d t k * psi q u|) :=
  ((passed_sum _ _ _ _ _ _).sub (he.mul_right _)).abs

lemma transfer (hd : 0 < d) (ht : bar t+b ≤ t) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑' k, if k < stop d t then f (t-d*k-b) else 0) ≤ ∑ j ∈ range (t+1), f j := by
  let g := fun k => t-d*k-b
  have hi : Set.InjOn g (range (stop d t) : Set ℕ) := by
    intro i hi j hj he
    have h₁ := (stop_iff hd).mp (mem_range.mp hi)
    have h₂ := (stop_iff hd).mp (mem_range.mp hj)
    unfold g at he
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  rw [tsum_eq_sum (s := range (stop d t)) (fun k hk => by simp [mt mem_range.mpr hk])]
  calc
    _ = ∑ j ∈ (range (stop d t)).image g, f j := by
      rw [sum_image hi]
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi,g]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        rw [mem_range]
        unfold g
        omega
      exact fun i _ _ => hf i

theorem kept_total (hq : Bias q) (hd : 0 < d) (ht : bar t+b ≤ t)
    (z : ℕ) : ∑' k, keptMass q d b (Fluctuations.target z) t k ≤ 1/(1-q) :=
  (transfer hd ht (hit_nonneg hq (Fluctuations.target z t))).trans (waiting_upper hq _ _)

theorem loss_layers (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    (ht : bar t+b ≤ t) (u : ℝ) (z : ℕ) :
    ∑' k, (keptMass q d b (Fluctuations.target z) t k - passedMass q u d b z t k) ≤
      1/(1-q) * price q u := by
  have he (k : ℕ) : keptMass q d b (Fluctuations.target z) t k - passedMass q u d b z t k =
      if k < stop d t then loss q u (Fluctuations.target z t) (t-d*k-b) else 0 := by
    unfold keptMass passedMass loss
    split <;> simp
  simp only [he]
  exact (transfer hd ht (loss_nonneg hq u _)).trans (loss_total hq hl _ _ _)

end

end Collatz.Reversal
