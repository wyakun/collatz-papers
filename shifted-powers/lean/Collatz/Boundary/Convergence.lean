module

public import Collatz.Passage
public import Collatz.Boundary.Rays

/-!
# Conventions at zero and convergence in the ordinary order

These statements make the initial value and the limiting operations in
the introduction, Lemma 6.6 and Theorem 6.7 explicit.
-/

@[expose] public section

namespace Collatz

open Filter Topology Finset Real MeasureTheory Powers Rates

theorem Passage.first_zero : Passage.first 0 = ⊤ := by
  simp [Passage.first]

theorem Passage.at_zero (t : ℕ) : (t : ℕ∞) < Passage.first 0 ∧ ¬0 < T^[t] 0 := by
  have h : T^[t] 0 = 0 := Function.iterate_fixed T_zero t
  exact ⟨Passage.after.mpr (fun _ _ _ => Nat.zero_le _), by rw [h]; simp⟩

namespace Boundary

/-- The geometric case of Lemma 6.6, including summability inside the disk. -/
theorem geometric_of_bounded {f : ℕ → ℂ} {c : ℂ}
    (hc : HasMean f c) (hb : ∃ B : ℝ, ∀ n, ‖f (n+1)‖ ≤ B) :
    Tendsto (fun r : ℝ => (1 - (r:ℂ)) * ∑' n : ℕ, f (n+1) * (r:ℂ)^(n+1))
      (𝓝[<] 1) (𝓝 c) := by
  refine cesaro_abel hc (fun r hr hlt => ?_)
  have hs : Summable (fun n : ℕ => r^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.le hlt)
  simpa only [Complex.ofReal_pow] using series_weighted hb hs

/-- Partials in their natural order cannot converge at or beyond the
higher-degree radius. This uses the lower bound in Theorem 1.1. -/
theorem not_ordered_on_or_outside {d : ℕ} (hd : 3 ≤ d) (z L : ℂ) (hz : exp (rate d) ≤ ‖z‖) :
    ¬ Tendsto (fun N : ℕ => ∑ n ∈ range N, (survival d (n+1) : ℂ) * z^(n+1)) atTop (𝓝 L) := by
  intro h
  have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simp only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] at ht
  obtain ⟨l, _, hl, _, hb⟩ := higher_survival hd
  have ht' := (ht.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < l by simpa using hl)))
  obtain ⟨n,hn,hv⟩ := (((tendsto_add_atTop_nat 1).eventually hb).and ht').exists
  have hh := one_le_pow₀ (n := n+1) ((one_le_div (exp_pos _)).mpr hz)
  have hx : l * (‖z‖ / exp (rate d))^(n+1) ≤ ‖(survival d (n+1) : ℂ) * z^(n+1)‖ := by
    have hp := (mul_pos hl hn.1).le.trans hn.2.1
    rw [norm_mul,Complex.norm_real,norm_of_nonneg hp,norm_pow,div_pow,div_eq_inv_mul,
      ← exp_nat_mul,← exp_neg,← neg_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn.2.1 (by positivity)
  exact (not_lt.mpr ((le_mul_of_one_le_right hl.le hh).trans hx)) hv

/-- Ordinary convergence at an exterior point would give absolute
convergence at a point strictly between that point and the circle. -/
theorem Circle.not_ordered_outside {a : ℕ → ℝ} {R : ℝ} (hc : Circle a R)
    (hr : 0 ≤ R) (z L : ℂ) (hz : R < ‖z‖) :
    ¬ Tendsto (fun N : ℕ => ∑ n ∈ range N, (a (n+1) : ℂ) * z^(n+1)) atTop (𝓝 L) := by
  intro h
  have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simp only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] at ht
  obtain ⟨r, hr', hl⟩ := exists_between hz
  have hp := hr.trans_lt hr'
  have hpos := hp.trans hl
  have hw : ‖(r:ℂ)‖ = r := Complex.norm_of_nonneg hp.le
  apply hc.2.1 (r:ℂ) (by rwa [hw])
  have hs : Summable (fun i : ℕ => (r/‖z‖)^(i+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hpos).mpr hl))
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))] with n hn
  calc
    _ = ‖(a (n+1):ℂ) * z^(n+1)‖ * (r/‖z‖)^(n+1) := by
      rw [norm_mul, norm_pow, hw, norm_mul, norm_pow, div_pow]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hn.le

end Boundary

end Collatz
