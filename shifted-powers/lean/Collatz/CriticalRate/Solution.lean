module

public import Collatz.CriticalRate.Cost

/-!
# The minimum and its strict improvement criterion
-/

@[expose] public section

namespace Collatz.CriticalRate

open Rates Set Real

noncomputable section

variable {β κ q : ℝ}

/-- The endpoint x = 0 attains the unperturbed rate, including at equality. -/
theorem regular_minimum (hb : slope ≤ β) (hk : threshold β ≤ κ) :
    IsLeast (values β κ) (rate 2) := by
  refine ⟨⟨0,⟨le_rfl,zero_le_one⟩,at_zero β κ⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [threshold_eq] at hk
  rw [← J_square,J_score tilt_slope]
  exact lower_bound hb ⟨tilt_slope.1.le,le_rfl⟩ hk hx

/-- If the chosen bias is below the slope, the value is strictly lower. -/
theorem improved_minimum (hb : slope ≤ β) (hq : q ∈ Ioo (1/2:ℝ) slope)
    (hk : score β q = κ) :
    IsLeast (values β κ) (score slope q) ∧ score slope q < rate 2 := by
  have hx := share_range hb hq.2
  have hh := Ioo_subset_Icc_self hq
  refine ⟨⟨⟨share β q,⟨hx.1.le,hx.2⟩,optimal_share hb hq hk⟩,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact lower_bound hb hh hk.le hx
  rw [← J_square,J_score tilt_slope]
  exact score_max slope_bias (bounded_bias hh) hq.2.ne

theorem improvement_iff (hb : slope ≤ β) (hk : 0 < κ) :
    sInf (values β κ) < rate 2 ↔ κ < threshold β := by
  by_cases ht : κ < threshold β
  · obtain ⟨q,⟨hq,h⟩,_⟩ := choose_bias hb hk ht
    obtain ⟨hm,hl⟩ := improved_minimum hb hq h
    exact iff_of_true (hm.csInf_eq.trans_lt hl) ht
  rw [(regular_minimum hb (le_of_not_gt ht)).csInf_eq]
  exact iff_of_false (lt_irrefl _) ht

theorem power_cost {d : ℕ} (hd : 3 ≤ d) :
    IsLeast (values 1 (log 2/d)) (rate d) ∧
      costAt 1 (log 2/d) ((slope-qd d)/(1-qd d)) = rate d := by
  have he : score 1 (qd d) = log 2/d := by
    rw [score,one_mul,sub_self,zero_mul,add_zero,twice_qd,log_rpow (by norm_num)]
    ring
  have hh := improved_minimum slope_bias.2.le
    (show qd d ∈ Ioo (1/2:ℝ) slope from ⟨(tilt_qd hd).1,qd_lt_slope hd⟩) he
  rw [← J_higher hd,J_score (tilt_qd hd)]
  exact ⟨hh.1,optimal_share slope_bias.2.le
    (show qd d ∈ Ioo (1/2:ℝ) slope from ⟨(tilt_qd hd).1,qd_lt_slope hd⟩) he⟩

end

end Collatz.CriticalRate
