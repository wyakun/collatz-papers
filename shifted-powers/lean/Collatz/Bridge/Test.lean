module

public import Collatz.Bridge.Renewal

/-!
# Tests on a moving strip

The pointwise estimates need hold only at the heights actually
retained in each finite sum.
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Filter Rates
open scoped Topology

variable {I : Type*} {F : Filter I} {D : Line} {A : ℝ}

theorem strip_tests (hD : D.Regular) (ha : 0 ≤ A) {x : I → ℝ}
    (hx : ∀ i, x i ≤ A) (j : ℕ) (f g : I → ℝ → ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ u ∈ D.strip j (x i), |f i u - g i u| ≤ ε) :
    Tendsto (fun i =>
      (∑ u ∈ D.strip j (x i), D.Q D.q j u * f i u) -
      (∑ u ∈ D.strip j (x i), D.Q D.q j u * g i u)) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := stripCost D.q A * decay j
  have hb : 0 < B := mul_pos (strip_pos hD.1 ha) (decay_pos j)
  let δ := ε / (B+1)
  have hd : 0 < δ := div_pos he (by positivity)
  have hδ : B*δ < ε := by
    rw [show B*δ = B*ε/(B+1) by unfold δ; ring,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hv δ hd] with i hi
  rw [Real.dist_eq,sub_zero,← sum_sub_distrib]
  apply lt_of_le_of_lt _ hδ
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (part_le hD ha (hx i) j) hd.le)
  rw [part,sum_mul]
  apply sum_le_sum
  intro u hu
  have hq := Q_nonneg hD j u
  rw [← mul_sub,abs_mul,abs_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left (hi u hu) hq

end Collatz.Bridge.Line
