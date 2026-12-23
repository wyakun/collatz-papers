module

public import Collatz.Oscillation.Jumps
public import Collatz.HigherProfile.Turn
public import Collatz.Bridge.Uniform
public import Collatz.SquareProfile.Dominated

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {q u v : ℝ} {n : ℕ}

def major (h : ℕ) := Z slope ^ h * poly h * (144 / varBit slope ^ 3)

lemma major_sum : Summable major := (geometric_quadratic tilt_slope.odds).mul_right _

lemma major_pos (h : ℕ) : 0 < major h := by
  have hv := varBit_pos slope_bias
  have hz := tilt_slope.odds.1
  unfold major poly
  positivity

lemma weighted_bound (n h : ℕ) :
    Z slope ^ h * standard.Q slope n (h+phase n) ≤ major h * decay n := by
  have hz := tilt_slope.odds.1
  have hv := varBit_pos slope_bias
  have hq := Q_upper regular_standard
    (show 0 ≤ (h:ℝ)+phase n from add_nonneg (by positivity) (phase_pos _).le)
    (add_le_add le_rfl (phase_lt n)) n
  refine (mul_le_mul_of_nonneg_left hq (pow_pos hz h).le).trans ?_
  change Z slope ^ h * (ballotCost slope _ * decay n) ≤ _
  rw [major,mul_assoc (Z slope^h),mul_assoc (Z slope^h)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hz h).le
  apply mul_le_mul_of_nonneg_right _ (decay_pos n).le
  rw [ballotCost,poly,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

lemma weighted_sum (n : ℕ) :
    Summable fun h : ℕ => Z slope ^ h * standard.Q slope n (h+phase n) := by
  refine (major_sum.mul_right (decay n)).of_nonneg_of_le ?_ (weighted_bound n)
  exact fun h => mul_nonneg (pow_pos tilt_slope.odds.1 _).le (Q_nonneg regular_standard _ _)

lemma centered_upper (hn : 0 < n) :
    massAt slope n ≤ (∑' h, major h) * decay n := by
  rw [massAt_Q tilt_slope hn,← tsum_mul_right]
  exact (weighted_sum n).tsum_le_tsum (weighted_bound n) (major_sum.mul_right _)

lemma centered_lower :
    ∀ᶠ n in atTop, density slope / 2 * decay n ≤ massAt slope n := by
  have hp := half_pos (density_pos slope_bias)
  filter_upwards [positive_rt regular_standard (A := 1) zero_le_one hp,eventually_gt_atTop 0]
    with n h hn
  have hc : standard.Compatible n (phase n) := ⟨bar n,by simp [standard,phase_form]⟩
  have hv := h _ (phase_lt n) hc
  have hu := mul_le_mul_of_nonneg_left (U_lower regular_standard (phase_pos n))
    (density_pos slope_bias).le
  rw [massAt_Q tilt_slope hn]
  apply le_trans _ ((weighted_sum n).le_tsum 0 fun _ _ =>
    mul_nonneg (pow_pos tilt_slope.odds.1 _).le (Q_nonneg regular_standard _ _))
  rw [decay,← mul_div_assoc,mul_one,div_le_iff₀ (pow_pos (rt_pos n) _),pow_zero,
    one_mul,Nat.cast_zero,zero_add]
  change |rt n^3 * standard.Q slope n (phase n) - density slope * standard.U (phase n)| < _ at hv
  linarith [(abs_lt.mp hv).1]

def delta (q : ℝ) := rate 2 - J q

lemma delta_slope : delta slope = 0 := by rw [delta,J_square,sub_self]

lemma delta_pos (hq : Tilt q) (hl : q < slope) : 0 < delta q := by
  rw [delta,← J_square,sub_pos,J_score hq,J_score tilt_slope]
  exact score_max slope_bias hq.bias hl.ne

lemma cyclic_bound (hq : Tilt q) (n : ℕ) :
    Z q ≤ Z q ^ phase n ∧ Z q ^ phase n ≤ 1 := HigherProfile.cyclic_bounds hq n

theorem change_bias (hq : Tilt q) (n : ℕ) :
    massAt q n = exp (-(n:ℝ)*delta q) * (Z slope ^ phase n / Z q ^ phase n) *
      massAt slope n := by
  rw [massAt_eq hq,massAt_eq tilt_slope,delta,← J_square,rpow_neg hq.odds.1.le,
    rpow_neg tilt_slope.odds.1.le,
    show -(n:ℝ)*(J slope-J q) = n*J q - n*J slope by ring,exp_sub]
  have hp := rpow_pos_of_pos tilt_slope.odds.1 (phase n)
  have hv := rpow_pos_of_pos hq.odds.1 (phase n)
  field_simp

lemma change_bounds (hq : Tilt q) (n : ℕ) :
    Z slope ≤ Z slope ^ phase n / Z q ^ phase n ∧
      Z slope ^ phase n / Z q ^ phase n ≤ 1 / Z q := by
  have hp := rpow_pos_of_pos hq.odds.1 (phase n)
  exact ⟨(le_div_iff₀ hp).mpr
    ((mul_le_of_le_one_right tilt_slope.odds.1.le (cyclic_bound hq n).2).trans (phase_bounds n).1),
    div_le_div₀ zero_le_one (phase_bounds n).2 hq.odds.1 (cyclic_bound hq n).1⟩

lemma massAt_order (hq : Tilt q) :
    SameOrder (massAt q) (fun n => exp (-(n:ℝ)*delta q) * decay n) := by
  have hd := density_pos slope_bias
  have hm : 0 < ∑' h, major h := major_sum.tsum_pos (fun h => (major_pos h).le) 0 (major_pos _)
  have hz := hq.odds.1
  have hZ := tilt_slope.odds.1
  refine ⟨Z slope * (density slope/2), 1 / Z q * ∑' h, major h,
    by positivity,by positivity,?_⟩
  filter_upwards [centered_lower,eventually_gt_atTop 0] with n hn hn'
  have hp := decay_pos n
  obtain ⟨h₁,h₂⟩ := change_bounds hq n
  rw [change_bias hq]
  refine ⟨by positivity,?_,?_⟩
  · rw [show ∀ x y z w : ℝ, x*y*(z*w)=z*x*(y*w) from fun _ _ _ _ => by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le) hn (by positivity)
      (mul_nonneg (exp_pos _).le (hZ.le.trans h₁))
  rw [show ∀ x y z w : ℝ, x*y*(z*w)=z*x*(y*w) from fun _ _ _ _ => by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) (centered_upper hn')
    (massAt_nonneg tilt_slope n) (by positivity)

lemma massAt_sum (hq : Tilt q) (hl : q ≤ slope) : Summable (massAt q) := by
  obtain ⟨l,b,_,hb,h⟩ := massAt_order hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hδ : 0 ≤ delta q := by
    rcases hl.eq_or_lt with rfl|hx
    · exact delta_slope.ge
    exact (delta_pos hq hx).le
  rw [← summable_nat_add_iff N]
  apply Summable.of_nonneg_of_le (fun _ => massAt_nonneg hq _)
    _ ((summable_nat_add_iff N).mpr (decay_sum.mul_left b))
  intro k
  refine (hN (k+N) (by omega)).2.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (decay_pos _).le (exp_le_one_iff.mpr ?_)) hb.le)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hδ

lemma decay_compare (hn : 0 < n) :
    1/8 * (1 / ((n:ℝ)*√(n:ℝ))) ≤ decay n ∧ decay n ≤ 1 / ((n:ℝ)*√(n:ℝ)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have ht : 0 < √(n:ℝ) := by positivity
  have hx : (n:ℝ)*√(n:ℝ) = √(n:ℝ)^3 := by
    rw [pow_succ,sq_sqrt hp.le]
  have he : √(n:ℝ) ≤ rt n := sqrt_le_sqrt (by linarith)
  have hr : rt n ≤ 2 * √(n:ℝ) := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [rt,sqrt_le_iff]
    constructor
    · positivity
    rw [mul_pow,sq_sqrt hp.le]
    linarith
  have hrp := rt_pos n
  rw [hx,decay,one_div_mul_one_div,show 8 * √(n:ℝ)^3 = (2*√(n:ℝ))^3 by ring]
  exact ⟨one_div_le_one_div_of_le (pow_pos (rt_pos _) _) (by gcongr),
    one_div_le_one_div_of_le (by positivity) (by gcongr)⟩

theorem massAt_asymptotic (hq : Tilt q) :
    SameOrder (massAt q) (fun n => exp (-(n:ℝ)*delta q) / ((n:ℝ)*√(n:ℝ))) := by
  obtain ⟨l,b,hl,hb,h⟩ := massAt_order hq
  refine ⟨l/8,b,by positivity,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  have hi := exp_pos (-(n:ℝ)*delta q)
  refine ⟨by positivity,le_trans ?_ hn.2.1,hn.2.2.trans ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (decay_compare hp).1 hi.le) hl.le)
    ring
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (decay_compare hp).2 hi.le) hb.le).trans_eq (by ring)

end

end Collatz.Oscillation
