module
public import Crossings.Geometry.Volume
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The slope at a differentiability point excludes an interior zero. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


theorem segment_indicator {A : Set ℝ} (hm : MeasurableSet A) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, A.indicator (1 : ℝ → ℝ) t) = volume.real (A ∩ Ioo a b) := by
  rw [intervalIntegral.integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_indicator_one hm,measureReal_restrict_apply hm]

/-- Only the fixed real slope 1/γ matters. The constant shift is
arbitrary, so the same proof covers the odd-unit improvement. -/
theorem strict_indicator_gain {A : Set ℝ} (hm : MeasurableSet A) {a d θ : ℝ}
    (bound : ∀ b ∈ Ioo a θ, (b-d)/gamma - (a-d) ≤ volume.real (A ∩ Ioo a b)) :
    ∀ᵐ b ∂volume.restrict (Ioo a θ), (b-d)/gamma - (a-d) < volume.real (A ∩ Ioo a b) := by
  have int : LocallyIntegrable (A.indicator (1 : ℝ → ℝ)) volume :=
    (locallyIntegrable_const (1:ℝ)).indicator hm
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral int] with b hb h
  apply lt_of_le_of_ne (bound b h)
  intro eq
  let f (u : ℝ) := (∫ t in a..u, A.indicator (1 : ℝ → ℝ) t) - (u-d)/gamma
  have min : IsLocalMin f b := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with u hu
    change f b ≤ f u
    dsimp [f]
    rw [segment_indicator hm h.1.le,segment_indicator hm hu.1.le]
    linarith [bound u hu]
  have der : HasDerivAt f (A.indicator (1 : ℝ → ℝ) b - 1/gamma) b :=
    (hb a).sub (((hasDerivAt_id' b).sub_const d).div_const gamma)
  have e := min.hasDerivAt_eq_zero der
  have pos := zero_lt_one.trans gamma_range.1
  by_cases mem : b ∈ A
  · rw [indicator_of_mem mem,Pi.one_apply,sub_eq_zero,eq_div_iff pos.ne',one_mul] at e
    exact gamma_range.1.ne e.symm
  · rw [indicator_of_notMem mem,sub_eq_zero] at e
    exact (div_pos one_pos pos).ne e

namespace Window
variable (W : Window U H J x)
include W

theorem strict_gain {S : ℝ → ℝ → Prop} {δ a : ℝ}
    (cost : W.LevelCost S δ) (ha : W.h₀ ≤ a) :
    ∀ᵐ b ∂volume.restrict (Ioo a W.θ),
      (b-δ)/gamma - (a-δ) < volume.real (W.G S ∩ Ioo a b) :=
  strict_indicator_gain (W.G_measurable S) (fun _ h => W.basic_gain cost ha h.1 h.2.le)

end Window
end Crossings.Geometry
