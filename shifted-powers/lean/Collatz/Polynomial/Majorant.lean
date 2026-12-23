module

public import Collatz.Polynomial.Fixed

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {k n m t h K c e : ℕ} {f : R[X]} {x a : R} {d : Condition}

open Collatz.Bridge (Line standard)

lemma sqrt_power_le (ht : t ≤ 2*n) (d : Condition) :
    √(t:ℝ)^power d ≤ 4 * poly n := by
  have ht' : (t:ℝ) ≤ 2*n := by exact_mod_cast ht
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hs : √(t:ℝ) ≤ 2*((n:ℝ)+1) :=
    sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  cases d with
  | high => rw [power,pow_one,poly]; nlinarith
  | safe =>
    rw [power,pow_succ,Real.sq_sqrt (by positivity),poly]
    nlinarith [mul_le_mul ht' hs (by positivity) (by positivity)]

def Dbound := 4 + 2 * (1 / varBit slope) + 2 * (576 / varBit slope^3)

lemma Dbound_pos : 0 < Dbound := by
  have hv := varBit_pos slope_bias
  unfold Dbound
  positivity

lemma tilted_cap (ht : n ≤ t) (hm : m ≤ n) (ha : d = safe → 0 ≤ start n m) (h : ℕ) :
    √(t:ℝ)^power d * tilted d n m t h ≤ Dbound * poly n * poly h := by
  have hv := varBit_pos slope_bias
  have hp : 0 < poly n := zero_lt_one.trans_le (poly_one n)
  have hp' : 0 < poly h := zero_lt_one.trans_le (poly_one h)
  have hx : 0 < 1 / varBit slope := by positivity
  have hy : 0 < 576 / varBit slope^3 := by positivity
  have hu := le_mul_of_one_le_right (mul_pos Dbound_pos hp).le (poly_one h)
  rcases le_total t (2*n) with ht'|ht'
  · refine le_trans (mul_le_of_le_one_right (by positivity)
      (show tilted d n m t h ≤ 1 from prob_le_one slope_bias _)) ?_
    exact (sqrt_power_le ht' d).trans ((mul_le_mul_of_nonneg_right
      (show 4 ≤ Dbound by unfold Dbound; linarith) hp.le).trans hu)
  cases d with
  | high =>
    have hb := Line.atom_upper Line.regular_standard (t-n) (finish t h-start n m)
    change standard.atom slope (t-n) (finish t h-start n m) * rt (t-n) ≤
      1 / varBit slope at hb
    rw [← as_atom ht] at hb
    rw [power,pow_one]
    refine (mul_le_mul_of_nonneg_right (dilate ht') (tilted_nonneg _ _ _ _ _)).trans ?_
    rw [mul_assoc,mul_comm (rt _)]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
      ((show 2*(1/varBit slope) ≤ Dbound by unfold Dbound; linarith).trans
        ((le_mul_of_one_le_right Dbound_pos.le (poly_one n)).trans hu))
  | safe =>
    apply (uniform_safe ht' hm (ha rfl) h).trans
    calc
      _ ≤ 576 / varBit slope ^ 3 * poly n * (2 * poly h) := by
        have hn : (n:ℝ)+1 ≤ poly n := by unfold poly; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hh : (h:ℝ)+2 ≤ 2 * poly h := by unfold poly; nlinarith [Nat.cast_nonneg (α := ℝ) h]
        gcongr
      _ = 2 * (576 / varBit slope^3) * poly n * poly h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold Dbound; linarith) hp.le) hp'.le

lemma price_credit (hm : m ≤ n) : price n m = exp (credit slope n m) := by
  rw [price_eq hm,div_eq_mul_inv, ← _root_.mul_inv, mul_comm (Z _ ^ m),weight_log tilt_slope,
    ← exp_neg, credit]
  congr 1
  ring

def priceBound := Dbound * ∑' h, Z slope ^ h * poly h

lemma priceBound_nonneg : 0 ≤ priceBound :=
  mul_nonneg Dbound_pos.le (tsum_nonneg fun h => mul_nonneg
    (pow_pos tilt_slope.odds.1 _).le (zero_le_one.trans (poly_one h)))

theorem chance_bound (ht : n ≤ t) (hm : m ≤ n) (ha : d = safe → 0 ≤ start n m) :
    factor d t * chance d n m t ≤ priceBound * poly n * exp (credit slope n m) := by
  have hsum := geometric_quadratic tilt_slope.odds
  have he : factor d t * chance d n m t = ∑' h, scaled d n m t h := by
    rw [factor,fair_total d hm ht]
    simp only [scaled,tsum_mul_left,mul_assoc]
  rw [he]
  refine (Summable.tsum_le_tsum ?_ (scaled_summable d hm ht)
    (hsum.mul_left (price n m * Dbound * poly n))).trans_eq ?_
  · intro h
    rw [rescale d hm ht]
    have hp := price_pos n m
    have hz := tilt_slope.odds.1
    exact (mul_le_mul ((le_abs_self _).trans (geom_bound n m t h)) (tilted_cap ht hm ha h)
      (mul_nonneg (by positivity) (tilted_nonneg _ _ _ _ _)) (by positivity)).trans_eq (by ring)
  rw [tsum_mul_left,priceBound,price_credit hm]
  ring

lemma rate_pos : 0 < rate 2 := J_square ▸ J_pos tilt_slope le_rfl

def largeCost (n k : ℕ) := (n:ℝ)*rate 2 - k*log 2

def cap (n m k : ℕ) :=
  poly n * (priceBound * exp (charge slope n m k) + 4 * exp (largeCost n k))

lemma Zoom.cap (hz : Zoom f.eval x k n) (hn : 0 < n) (d : Condition) (t : ℕ) :
    factor d t * massAt f d k x t ≤ Local.cap n (weight (f.eval x) n) k := by
  have hp := priceBound_nonneg
  have hn' := zero_le_one.trans (poly_one n)
  have hh : 0 ≤ factor d t := by unfold factor time; positivity
  rw [Local.cap,mul_add]
  rcases le_total n t with ht|ht
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [hz.mass_eq hn d ht,mul_div_assoc',charge,← exp_shift]
    split
    next he =>
      have ha (hd : d = safe) : 0 ≤ start n (weight (f.eval x) n) :=
        (sub_pos.mpr (good_iff.mp (he hd) n hn le_rfl)).le
      exact (div_le_div_of_nonneg_right (chance_bound ht (weight_le _ _) ha)
        (by positivity : (0:ℝ) ≤ 2^k)).trans_eq (by ring)
    rw [mul_zero,zero_div]
    positivity
  refine le_add_of_nonneg_of_le (by positivity) ?_
  apply (mul_le_mul_of_nonneg_left (massAt_le _ _ _ _ _) hh).trans
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ht : (t:ℝ) ≤ n) rate_pos.le)
  rw [factor,time,largeCost,← exp_shift]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (sqrt_power_le (by omega : t ≤ 2*n) d)
    he (exp_pos _).le (by positivity)) (by positivity : (0:ℝ) ≤ 1/2^k)).trans_eq (by ring)

lemma Zoom.ratio_bound (hz : Zoom f.eval x k n) (hn : 0 < n) (d : Condition)
    (he : 0 < denom d t) (hf : base d * Z slope / 2 ≤ factor d t * denom d t) :
    (denom d t)⁻¹ * massAt f d k x t ≤
      Local.cap n (weight (f.eval x) n) k / (base d * Z slope / 2) := by
  apply (le_div_iff₀' (half_pos (mul_pos (base_pos d) tilt_slope.odds.1))).mpr
  refine (mul_le_mul_of_nonneg_right hf (mul_nonneg (inv_pos.mpr he).le
    (massAt_nonneg _ _ _ _ _))).trans ?_
  rw [mul_assoc,← mul_assoc (denom _ _),mul_inv_cancel₀ he.ne',one_mul]
  exact hz.cap hn d t

end

end Collatz.Local
