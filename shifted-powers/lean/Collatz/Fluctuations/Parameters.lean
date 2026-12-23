module

public import Collatz.Fluctuations.Distribution
public import Collatz.Rates.Main

/-!
# Center and scale of the initial run
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

def center (q : ℝ) := (slope-q)/(1-q)

def spread (q : ℝ) := √(1-center q) * √(varBit q) / (1-q)

def massGrid (q : ℝ) (d t : ℕ) :=
  gaussian (center q*t/d) (spread q*√t/d)

variable {q : ℝ} {d : ℕ}

lemma center_pos (hq : Bias q) (hl : q < slope) : 0 < center q :=
  div_pos (sub_pos.mpr hl) hq.compl.1

lemma center_eq (hq : Bias q) : (1-center q)*(1-q) = 1-slope := by
  rw [center,sub_mul,one_mul,div_mul_cancel₀ _ hq.compl.1.ne']
  ring

theorem center_lt (hq : Bias q) : center q < slope := by
  rw [center,div_lt_iff₀ hq.compl.1]
  nlinarith [hq.1,slope_bias.2]

lemma rest_pos (hq : Bias q) : 0 < 1-center q :=
  sub_pos.mpr ((center_lt hq).trans slope_bias.2)

theorem spread_pos (hq : Bias q) : 0 < spread q := by
  have := rest_pos hq
  have := varBit_pos hq
  have := hq.compl.1
  unfold spread
  positivity

theorem spread_sq (hq : Bias q) :
    spread q ^ 2 = (1-slope)*q/(1-q)^2 := by
  rw [spread,div_pow,mul_pow,sq_sqrt (rest_pos hq).le,sq_sqrt (varBit_pos hq).le,
    varBit,← center_eq hq]
  ring

lemma sqrt_grows : Tendsto (fun t : ℕ => √(t:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma sqrt_little : Tendsto (fun t : ℕ => √(t:ℝ) / t) atTop (𝓝 0) := by
  apply (sqrt_grows.const_div_atTop 1).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  exact (sq_sqrt (by positivity : 0 ≤ (t:ℝ))).symm

theorem fine (hq : Bias q) (hl : q < slope) (hd : 0 < d) :
    Mesh (fun t => center q*t/d) (fun t => spread q*√t/d) where
  grows := (sqrt_grows.const_mul_atTop (spread_pos hq)).atTop_div_const (by positivity)
  interior x := by
    have ht := ((sqrt_little.const_mul (spread q)).mul_const x).const_add (center q)
    rw [mul_zero,zero_mul,add_zero] at ht
    filter_upwards [ht.eventually (Ioi_mem_nhds (center_pos hq hl)),
      eventually_gt_atTop 0] with t h hp
    have h' := mul_nonneg (le_of_lt h) (show (0:ℝ) ≤ t by positivity)
    rw [div_mul_eq_mul_div,← add_div]
    apply div_nonneg _ (by positivity)
    convert h' using 1
    field_simp

lemma standard (hd : 0 < d) (q : ℝ) (t k : ℕ) :
    node (center q*t/d) (spread q*√t/d) k =
      node (center q*t) (spread q*√t) (d*k) := by
  unfold node
  rw [Nat.cast_mul,div_div_eq_mul_div]
  congr 1
  field_simp

theorem massGrid_eq (hd : 0 < d) (q : ℝ) (t k : ℕ) :
    massGrid q d t k = d*gaussian (center q*t) (spread q*√t) (d*k) := by
  rw [massGrid,gaussian,standard hd,gaussian]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end

end Collatz.Fluctuations
