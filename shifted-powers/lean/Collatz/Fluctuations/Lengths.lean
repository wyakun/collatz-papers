module

public import Collatz.Fluctuations.AllLengths

/-!
# Sampling the suffix lengths of a shifted power
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open Powers

def keptMass (q : ℝ) (d b : ℕ) (z : ℕ → ℕ) (t k : ℕ) :=
  if k < stop d t then hit q (z t) (t-d*k-b) else 0

def expected (q : ℝ) (d t k : ℕ) :=
  (1/((d:ℝ)*(1-q))) * massGrid q d t k

variable {q : ℝ} {d : ℕ} {z : ℕ → ℕ}

lemma expected_eq (hd : 0 < d) (q : ℝ) (t k : ℕ) :
    expected q d t k = (1/(1-q))*gaussian (center q*t) (spread q*√t) (d*k) := by
  rw [expected,massGrid_eq hd]
  have hh : (d:ℝ) ≠ 0 := by positivity
  rw [← mul_assoc,mul_comm (d:ℝ) (1-q),← div_div,div_mul_cancel₀ _ hh]

theorem keptMass_eq (hd : 0 < d) (hq : Bias q) {b t : ℕ} (ht : bar t+b ≤ t)
    (z : ℕ → ℕ) (k : ℕ) :
    keptMass q d b z t k = 1/(1-q)*lengths q b z t (d*k) := by
  simp only [keptMass,lengths,stop_iff hd,and_iff_left ht]
  split
  · rw [← mul_assoc,one_div,inv_mul_cancel₀ hq.compl.1.ne',one_mul]
  rw [mul_zero]

/-- The Gaussian approximation after sampling every d-th length. -/
theorem length_limit (hq : Bias q) (hl : q < slope) (hz : Target z) (hd : 0 < d) (b : ℕ) :
    Tendsto (fun t => ∑' k, |keptMass q d b z t k - expected q d t k|)
      atTop (𝓝 0) := by
  have hh := (all_lengths hq hl hz b).const_mul (1/(1-q))
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun t => tsum_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [remains b,(full_mesh hq hl).grows.eventually (eventually_ge_atTop 1)]
    with t ht hs
  let f := fun m => |lengths q b z t m - gaussian (center q*t) (spread q*√t) m|
  have hf : Summable f := ((lengths_sum _ _ _ _).sub (gaussian_sum hs _)).abs
  have hi : Function.Injective (fun k => d*k) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have h' := tsum_comp_le_tsum_of_inj hf (fun _ => abs_nonneg _) hi
  have hp : 0 ≤ 1/(1-q) := div_nonneg zero_le_one hq.compl.1.le
  simp only [keptMass_eq hd hq ht,expected_eq hd,← mul_sub,abs_mul,abs_of_nonneg hp,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h' hp

end

end Collatz.Fluctuations
