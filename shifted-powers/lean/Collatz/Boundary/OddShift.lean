module

public import Collatz.Passage
public import Collatz.Boundary.Circle
public import Collatz.Boundary.Renewal

/-!
# The exact fair-word law for the second shift in odd degree

Corollary 7.7. Keep the positive-time restriction explicit. The empty
fair word contributes the constant term of the renewal series.
-/

@[expose] public section

namespace Collatz.Boundary

open Classical Powers Rates Bridge Bridge.Line SquareProfile.Condition FixedPrefix

noncomputable section

/-- A single prescribed one followed by fair bits. The last prefix
already enforces the endpoint condition in `keep`. -/
lemma one_bit_chance (n : ℕ) :
    chance safe 1 1 (n+1) = law (1/2) n (standard.Stays headHeight) := by
  have hh : headHeight = start 1 1 := by simp [headHeight, rise, standard, start]
  have hc : count (allOdd 1) = 1 := ones_allOdd le_rfl
  rw [hh, chance, Nat.add_sub_cancel, law_prob, prob_sum, fair]
  apply Finset.sum_congr rfl
  intro w _
  have hk : keep safe 1 1 (n+1) w ↔ holds safe 1 1 w := by
    have hv := viable (by decide : 0 < 1) (allOdd 1) w (allOdd_safe _) safe
    rw [SquareProfile.event, safe_join (by decide) _ _ (allOdd_safe _), hc, Nat.add_comm 1 n] at hv
    exact hv.symm
  simp only [match_path, hk, ← weight_ofFn, Oscillation.fair, List.length_ofFn]

/-- Every even parameter fails immediately, and the odd half has
exactly the conditional law of a fair word beginning with one. -/
theorem odd_second_survival {d t : ℕ} (hd : 2 ≤ d) (ho : d % 2 = 1) (ht : 0 < t) :
    surviveTwo d t = Oscillation.positiveMass (1/2) t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [survival_only hd ht, odd_layer (by omega : 0 < d) (by rw [zeros_odd ho]; omega),
    zeros_odd ho, one_bit_chance, first_bit]

theorem odd_second_path {d t : ℕ} (hd : 2 ≤ d) (ho : d % 2 = 1) (ht : 0 < t) :
    Passage.path (fun m => m^d - 2) t = Oscillation.positiveMass (1/2) t := by
  rw [(Passage.second_shift d).1, odd_second_survival hd ho ht]

/-- At every point of the closed fair-word disk both series sum
absolutely and the constant terms differ by one. -/
theorem odd_second_series {d : ℕ} (hd : 2 ≤ d) (ho : d % 2 = 1)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (rate 2)) :
    gf (surviveTwo d) z = fairSeries z - 1 := by
  rw [gf, fairSeries, (fair_summable (d := 2) le_rfl hz).of_norm.tsum_eq_zero_add]
  simp only [odd_second_survival hd ho (Nat.succ_pos _), empty_mass, Complex.ofReal_one,
    pow_zero, mul_one, add_sub_cancel_left]

end

end Collatz.Boundary
