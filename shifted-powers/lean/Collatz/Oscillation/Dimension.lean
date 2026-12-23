module

public import Collatz.Oscillation.Number
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ε l r : ℝ} {s : Finset ℕ}

/-- The box dimension is the common limit of the upper and lower quotients. -/
def HasBoxDimension (K : Set ℝ) (a : ℝ) :=
  Tendsto (fun ε => log (number K ε) / log (1/ε)) (𝓝[>] 0) (𝓝 a)

lemma order_dimension {K : Set ℝ} {g : ℝ → ℝ}
    (ho : OrderAtZero (fun ε => (number K ε:ℝ)) g)
    (h : Tendsto (fun ε => log (g ε) / logScale ε) (𝓝[>] 0) (𝓝 a)) :
    HasBoxDimension K a := by
  obtain ⟨c,C,hc,hC,hb⟩ := ho
  have hl := (logScale_grows.const_div_atTop (log c)).add h
  have hu := (logScale_grows.const_div_atTop (log C)).add h
  rw [zero_add] at hl hu
  have hp := logScale_grows.eventually (eventually_gt_atTop 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hb,hp] with ε hε hδ
    rw [← add_div,← log_mul hc.ne' hε.1.ne']
    exact div_le_div_of_nonneg_right (log_le_log (mul_pos hc hε.1) hε.2.1) hδ.le
  filter_upwards [hb,hp] with ε hε hδ
  rw [← add_div,← log_mul hC.ne' hε.1.ne']
  exact div_le_div_of_nonneg_right
    (log_le_log ((mul_pos hc hε.1).trans_le hε.2.1) hε.2.2) hδ.le

theorem square_dimension : HasBoxDimension (limits 2) (2/3) := by
  apply order_dimension square_cover
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,logScale_grows.eventually (eventually_gt_atTop 0)]
    with ε he hl
  have hp : 0 < ε := he
  have hh : log ε ≠ 0 := by
    rw [logScale,one_div,log_inv] at hl
    linarith
  rw [powerScale,log_rpow hp,logScale,one_div,log_inv]
  field_simp

theorem higher_dimension (hd : 3 ≤ d) : HasBoxDimension (limits d) 0 := by
  apply order_dimension (higher_cover hd)
  simpa only [Function.comp_def,rpow_one] using
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp logScale_grows

end

end Collatz.Oscillation
