module

public import Collatz.FixedPrefix.Bounds

/-!
# Summing across endpoint excesses
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {n m t : ℕ}

lemma control (c : Condition) (hm : m ≤ n) (ha : c = safe → 0 ≤ start n m) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ t, 2*n ≤ t → ∀ h,
      ‖scaled c n m t h - target c n m t h‖ ≤ g h := by
  obtain ⟨C,hC⟩ := tilt_bound c hm ha
  obtain ⟨D,hD⟩ := lead_bound c n m
  refine ⟨_,(geometric_quadratic tilt_slope.odds).mul_left (price n m * (C+D)),?_⟩
  intro t ht h
  change _ ≤ price n m * (C+D) * (Z slope ^ h * poly h)
  have hp := price_pos n m
  have hz := tilt_slope.odds.1
  rw [Real.norm_eq_abs,rescale c hm (by omega : n ≤ t),target,← mul_sub,abs_mul]
  apply (mul_le_mul (geom_bound n m t h) (abs_sub _ _) (abs_nonneg _) (by positivity)).trans
  rw [abs_of_nonneg (mul_nonneg (by positivity) (tilted_nonneg _ _ _ _ _))]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hC t ht h) (hD t h))
    (by positivity)).trans_eq (by ring)

lemma target_formula (c : Condition) (n m t h : ℕ) :
    target c n m t h = density slope * price n m * fromLeft c n m * rightWeight c t h := by
  cases c <;> simp only [target,lead,fromRight,rightWeight,finish_phase] <;> ring

lemma scaled_summable (c : Condition) (hm : m ≤ n) (ht : n ≤ t) :
    Summable (scaled c n m t) := by
  apply summable_of_ne_finset_zero (s := range (t+1))
  intro h hh
  rw [mem_range] at hh
  have he : fair (L := t-n) (cell c n m t h) = 0 := by
    apply sum_eq_zero
    intro w _
    exact ite_eq_right (fun hv : cell c n m t h w => by
      have := hv.1
      have := count_le w
      omega)
  rw [scaled,he,mul_zero,mul_zero]

theorem fixed_total (c : Condition) (hm : m ≤ n) (ha : c = safe → 0 ≤ start n m) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ power c * (time t * chance c n m t) -
      density slope * price n m * fromLeft c n m * total (rightWeight c t)) atTop (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := control c hm ha
  have hu : ∀ᶠ t : ℕ in atTop, ∀ j, ‖scaled c n m t j - target c n m t j‖ ≤ g j := by
    filter_upwards [eventually_ge_atTop (2*n)] with t ht
    exact h t ht
  have hd := tendsto_tsum_of_dominated_convergence (g := fun _ => 0)
    hg (limit_cell c hm) hu
  rw [tsum_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_ge_atTop n] with t ht
  have htarg : Summable (target c n m t) :=
    ((right_sum c t).mul_left _).congr fun h => (target_formula _ _ _ _ _).symm
  rw [(scaled_summable c hm ht).tsum_sub htarg,fair_total c hm ht]
  simp only [scaled,target_formula,tsum_mul_left,total]

theorem fixed_survival (hm : m ≤ n) (ha : 0 ≤ start n m) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ 3 * (time t * chance safe n m t) -
      density slope * ((Z slope^m)⁻¹ / B slope ^ n) * standard.flip.U (start n m) *
        ∑' h : ℕ, Z slope ^ ((h:ℝ)+phase t) * standard.U (h+phase t)) atTop (𝓝 0) := by
  rw [← price_eq hm]
  exact fixed_total safe hm (fun _ => ha)

lemma high_right (t : ℕ) :
    total (rightWeight high t) = Z slope ^ phase t / (1-Z slope) := by
  simp only [total,rightWeight,odds_power,tsum_mul_right,
    tsum_geometric_of_lt_one tilt_slope.odds.1.le tilt_slope.odds.2]
  ring

/-- Endpoint tests impose no restriction at the join. -/
theorem fixed_high (hm : m ≤ n) :
    Tendsto (fun t : ℕ => Real.sqrt t * (time t * chance high n m t) -
      density slope * price n m * total (rightWeight high t)) atTop (𝓝 0) := by
  simpa only [power, pow_one, fromLeft, mul_one] using
    fixed_total high hm (by simp)

end

end Collatz.FixedPrefix
