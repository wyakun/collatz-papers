module

public import Collatz.Matching.Merge
public import Collatz.Matching.Positive
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The excess time under an independent geometric law
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

/-- s positive gaps of total s+n with common mean μ.
The first letter is prescribed odd. -/
def mass (μ : ℝ) (s n : ℕ) :=
  ((words s (s+n)).card:ℝ) * (μ⁻¹)^s * (1-μ⁻¹)^n

variable {μ t : ℝ} {s : ℕ}

lemma inverse_bounds (hm : 1 < μ) : 0 < μ⁻¹ ∧ μ⁻¹ < 1 :=
  ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hm⟩

lemma nonneg (hm : 1 < μ) (s n : ℕ) : 0 ≤ mass μ s n := by
  obtain ⟨ha,hb⟩ := inverse_bounds hm
  exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hb.le) _)

theorem generating (hm : 1 < μ) (hs : 0 < s) (ht : 0 ≤ t) (hu : t ≤ 1) :
    HasSum (fun n => mass μ s n * t^n) ((μ⁻¹ / (1-(1-μ⁻¹)*t))^s) := by
  obtain ⟨ha,hb⟩ := inverse_bounds hm
  have he : ‖(1-μ⁻¹)*t‖ < 1 := by
    rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) ht)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hb.le) hu).trans_lt (by linarith)
  cases s with
  | zero => omega
  | succ s =>
    have hh := (hasSum_choose_mul_geometric_of_norm_lt_one s he).mul_left ((μ⁻¹)^(s+1))
    rw [mul_one_div,← div_pow] at hh
    refine hh.congr_fun (fun n => ?_)
    rw [mass,show s+1+n = (n+s)+1 by omega,cardinal,mul_pow]
    ring

theorem normalized (hm : 1 < μ) (hs : 0 < s) : HasSum (mass μ s) 1 := by
  have ht := generating hm hs zero_le_one le_rfl
  simpa only [mul_one,one_pow,sub_sub_cancel,div_self (inverse_bounds hm).1.ne'] using ht

/-- The half-weighted generating function has an effective base
for all μ, including arbitrarily large μ. -/
theorem half (hm : 1 < μ) (hs : 0 < s) :
    HasSum (fun n => mass μ s n * (1/2:ℝ)^n) ((2/(1+μ))^s) := by
  have ht := generating hm hs (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₁ : μ⁻¹ / (1-(1-μ⁻¹)*(1/2)) = 2/(1+μ) := by
    have h : 0 < μ := by linarith
    have hb : 0 < 1-(1-μ⁻¹)*(1/2) := by linarith [(inverse_bounds hm).1]
    rw [div_eq_div_iff hb.ne' (by positivity)]
    field_simp
    ring
  rwa [h₁] at ht

end

end Collatz.GapLaw
