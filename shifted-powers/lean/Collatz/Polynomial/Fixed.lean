module

public import Collatz.Polynomial.Upper
public import Collatz.ShiftComparison.SquareOrder

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

open ShiftComparison
variable {n m k t : ℕ} {f : R[X]} {x a : R} {r : ℝ}

def denom (d : Condition) : ℕ → ℝ := match d with
  | safe => survival 2
  | high => endpoint 2

def base (d : Condition) : ℝ := match d with
  | safe => D₂ * A₂
  | high => endCoeff

lemma base_pos (d : Condition) : 0 < base d := by
  cases d
  · exact endCoeff_pos
  · exact mul_pos D₂_pos A₂_pos

def factor (d : Condition) (t : ℕ) := Real.sqrt t ^ power d * time t

lemma floor_bound (d : Condition) :
    ∀ᶠ t in atTop, base d * Z slope / 2 ≤ factor d t * denom d t := by
  cases d with
  | high => simpa only [factor,power,pow_one,base,endScale,denom] using end_floor
  | safe => exact survival_floor

lemma denom_pos (d : Condition) : ∀ᶠ t in atTop, 0 < denom d t := by
  filter_upwards [floor_bound d] with t ht
  have hp := (half_pos (mul_pos (base_pos d) tilt_slope.odds.1)).trans_le ht
  exact pos_of_mul_pos_right hp (by unfold factor time; positivity)

lemma square_model (d : Condition) :
    Tendsto (fun t => factor d t * denom d t - base d * total (rightWeight d t)) atTop (𝓝 0) := by
  cases d with
  | high =>
    simpa only [factor,power,pow_one,base,denom,mul_assoc] using end_model
  | safe =>
    simpa only [factor,power,base,denom,mul_assoc] using (show
      Tendsto (fun t : ℕ => Real.sqrt t ^ 3 * (time t * survival 2 t) -
        D₂ * A₂ * total (rightWeight safe t)) atTop (𝓝 0) from survival_total)

def coefficient (d : Condition) (n m : ℕ) :=
  Bridge.density slope * price n m * fromLeft d n m / base d

lemma coefficient_pos (d : Condition) (h : d = safe → 0 < start n m) :
    0 < coefficient d n m := by
  refine div_pos (mul_pos (mul_pos (Bridge.density_pos slope_bias) (price_pos _ _)) ?_)
    (base_pos d)
  cases d with
  | high => exact one_pos
  | safe =>
    exact zero_lt_one.trans_le (Bridge.Line.U_lower Bridge.Line.regular_standard.flip (h rfl))

theorem chance_ratio (d : Condition) (hm : m ≤ n) (h : d = safe → 0 ≤ start n m) :
    Tendsto (fun t => chance d n m t / denom d t) atTop (𝓝 (coefficient d n m)) := by
  apply quotient (half_pos (mul_pos (base_pos d) tilt_slope.odds.1)) (floor_bound d)
  have hh := (fixed_total d hm h).sub ((square_model d).const_mul (coefficient d n m))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards with t
  dsimp only [coefficient,factor]
  have := base_pos d
  field_simp
  ring

def jointCoeff (d : Condition) (x : R) (k n : ℕ) :=
  if Usable d x n then coefficient d n (weight x n) / 2^k else 0

theorem Zoom.ratio (hz : Zoom f.eval x k n) (hn : 0 < n) (d : Condition) :
    Tendsto (fun t => massAt f d k x t / denom d t)
      atTop (𝓝 (jointCoeff d (f.eval x) k n)) := by
  rw [jointCoeff]
  split
  next h =>
    have hj (hd : d = safe) : 0 < start n (weight (f.eval x) n) :=
      sub_pos.mpr (good_iff.mp (h hd) n hn le_rfl)
    apply ((chance_ratio d (weight_le _ _) fun hd => (hj hd).le).div_const
      (2^k:ℝ)).congr'
    filter_upwards [eventually_ge_atTop n] with t ht
    rw [hz.mass_eq hn d ht,ite_eq_left h,div_right_comm]
  next h =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with t ht
    rw [hz.mass_eq hn d ht,ite_eq_right h,zero_div,zero_div]

lemma jointCoeff_pos (hn : 0 < n) {d : Condition} (h : Usable d x n) (k : ℕ) :
    0 < jointCoeff d x k n := by
  rw [jointCoeff,ite_eq_left h]
  exact div_pos (coefficient_pos d fun hd => sub_pos.mpr
    (good_iff.mp (h hd) n hn le_rfl)) (by positivity)

theorem regular_heavy (hr : rate 2 < r) (h : (regularSet f).Nonempty) :
    Heavy r (massAt f safe 0 0) := by
  obtain ⟨x,hx,ha⟩ := h
  obtain ⟨k,n,hn,hz⟩ := regular hx
  have hpos := jointCoeff_pos hn (show Usable safe (f.eval x) n from fun _ => ha n) k
  obtain ⟨c,C,hc,-,H⟩ := positive_transfer hpos (hz.ratio hn safe) square_survival
  refine Heavy.of_lower hr hc ?_
  filter_upwards [H] with t ht
  exact ht.2.1.trans (massAt_root _ _ _ _ _)

end

end Collatz.Local
