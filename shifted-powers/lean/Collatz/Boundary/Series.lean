module

public import Collatz.Boundary.Abel
public import Collatz.Boundary.Averages
public import Collatz.Rates.Main
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

/-- Generating function of survival on the integer parameter block, with no constant term. -/
def generating (d : ℕ) (z : ℂ) := ∑' n : ℕ, (survival d (n+1) : ℂ) * z^(n+1)

theorem summable_iff (hd : 3 ≤ d) (z : ℂ) :
    Summable (fun n : ℕ => (survival d (n+1) : ℂ) * z^(n+1)) ↔ ‖z‖ < exp (rate d) := by
  rw [summable_nat_add_iff (f := fun n => (survival d n : ℂ) * z^n)]
  obtain ⟨l,u,hl,hu,h⟩ := higher_survival hd
  have hb : ∀ᶠ n : ℕ in atTop,
      l * (‖z‖ / exp (rate d))^n ≤ ‖(survival d n : ℂ) * z^n‖ ∧
      ‖(survival d n : ℂ) * z^n‖ ≤ u * (‖z‖ / exp (rate d))^n := by
    filter_upwards [h] with n hn
    have hp := (mul_pos hl hn.1).le.trans hn.2.1
    rw [norm_mul,Complex.norm_real,norm_of_nonneg hp,norm_pow,div_pow,div_eq_inv_mul,
      ← exp_nat_mul,← exp_neg,← neg_mul,← mul_assoc,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right hn.2.1 (by positivity),
      mul_le_mul_of_nonneg_right hn.2.2 (by positivity)⟩
  constructor
  · intro hs
    by_contra! hz
    obtain ⟨n,hn,hv⟩ := (hb.and (hs.tendsto_atTop_zero.norm.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < l by simpa using hl)))).exists
    have hh := one_le_pow₀ (n := n) ((one_le_div (exp_pos _)).mpr hz)
    exact (not_lt.mpr ((le_mul_of_one_le_right hl.le hh).trans hn.1)) hv
  · intro hz
    apply Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one (exp_pos _)).mpr hz)).mul_left u)
    rw [Nat.cofinite_eq_atTop]
    exact hb.mono fun n hn => hn.2

theorem analytic_inside (hd : 3 ≤ d) {z : ℂ} (hz : ‖z‖ < exp (rate d)) :
    AnalyticAt ℂ (generating d) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have h : ‖(r:ℂ)‖ = r := by
    rw [Complex.norm_real,Real.norm_of_nonneg ((_root_.norm_nonneg z).trans hr.le)]
  have hs := ((summable_iff hd (r:ℂ)).mpr (h.trans_lt hr')).norm
  have ho : IsOpen {w : ℂ | ‖w‖ < r} := isOpen_lt continuous_norm continuous_const
  have hi : DifferentiableOn ℂ (generating d) {w : ℂ | ‖w‖ < r} := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℕ) (w : ℂ) => (survival d (n+1) : ℂ) * w^(n+1))
      hs (fun _ => by fun_prop) ho
    intro n w hw
    rw [norm_mul,norm_mul,norm_pow,norm_pow,h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hw) _) (norm_nonneg _)
  exact hi.analyticOnNhd ho z hr

lemma twist_term (hd : 3 ≤ d) (j t : ℕ) (r : ℝ) :
    twist d j t * (r:ℂ)^t = (survival d t : ℂ) * ((r:ℂ) * point d j)^t := by
  rw [twist,scaled,scaleP,ite_eq_right (by omega),HigherProfile.rescale,exp_nat_mul,
    point,mul_pow,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma inside (d j : ℕ) {r : ℝ} (hr : 0 < r) (hl : r < 1) :
    ‖(r:ℂ) * point d j‖ < exp (rate d) := by
  rw [norm_mul,Complex.norm_real,norm_of_nonneg hr.le,norm_point]
  exact mul_lt_of_lt_one_left (exp_pos _) hl

theorem radial_limit (hd : 3 ≤ d) (j : ℕ) :
    Tendsto (fun r : ℝ => (1-(r:ℂ)) * generating d (r * point d j))
      (𝓝[<] 1) (𝓝 (transform d j)) := by
  have h (r : ℝ) (hr : 0 < r) (hl : r < 1) :
      Summable (fun n : ℕ => twist d j (n+1) * (r:ℂ)^(n+1)) := by
    simp_rw [twist_term hd]
    exact (summable_iff hd _).mpr (inside d j hr hl)
  have ht := cesaro_abel (twisted_average (by omega : 2 ≤ d) j) h
  simp_rw [twist_term hd] at ht
  exact ht

end

end Collatz.Boundary
