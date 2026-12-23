module

public import Collatz.Fluctuations.Parameters

/-!
# Scaled positions and target counts
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

/-- The auxiliary index m is the length of the priced run.
All integer lengths are used before retaining the multiples of d. -/
def Central (q x : ℝ) (m : ℕ → ℕ) :=
  Tendsto (fun t : ℕ => node (center q*t) (spread q*√t) (m t)) atTop (𝓝 x)

/-- Perturbations of the target zero count by less than the central scale. -/
def Target (z : ℕ → ℕ) :=
  Tendsto (fun t => ((z t:ℝ)-(1-slope)*t)/√t) atTop (𝓝 0)

lemma target_of_bounded {z : ℕ → ℕ} {A : ℝ}
    (h : ∀ᶠ t : ℕ in atTop, |(z t:ℝ)-(1-slope)*t| ≤ A) : Target z := by
  rw [Target,tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sqrt_grows.const_div_atTop A) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h] with t ht
  rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right ht (by positivity)

def target (b t : ℕ) := t - (bar t+b)

lemma remains (b : ℕ) : ∀ᶠ t : ℕ in atTop, bar t+b ≤ t := by
  filter_upwards [eventually_ge_atTop (3*(b+1))] with t ht
  have hp : (3:ℝ)*(b+1) ≤ t := by exact_mod_cast ht
  have hh := mul_le_mul_of_nonneg_left slope_bounds.2.le (Nat.cast_nonneg (α := ℝ) t)
  exact_mod_cast (show (bar t:ℝ)+b ≤ t by linarith [bar_le t])

theorem target_fixed (b : ℕ) : Target (target b) := by
  apply target_of_bounded (A := b+1)
  filter_upwards [remains b] with t h
  rw [target,Nat.cast_sub h,Nat.cast_add,abs_le]
  constructor <;> linarith [bar_gt t,bar_le t,Nat.cast_nonneg (α := ℝ) b]

variable {q x : ℝ} {m z : ℕ → ℕ}

theorem Central.root (hp : Central q x m) (hq : Bias q) :
    Tendsto (fun t => ((m t:ℝ)-center q*t)/√t) atTop (𝓝 (spread q*x)) := by
  unfold Central at hp
  have he := hp.const_mul (spread q)
  refine he.congr' ?_
  filter_upwards with t
  rw [node,mul_comm (spread q) (√(t:ℝ)),← div_div, mul_div_cancel₀ _ (spread_pos hq).ne']

lemma proportion {n : ℕ → ℕ} {u v : ℝ}
    (h : Tendsto (fun t => ((n t:ℝ)-u*t)/√t) atTop (𝓝 v)) :
    Tendsto (fun t => (n t:ℝ)/t) atTop (𝓝 u) := by
  have ht := (h.mul sqrt_little).add_const u
  rw [mul_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  ring

lemma Central.proportion (hp : Central q x m) (hq : Bias q) :
    Tendsto (fun t => (m t:ℝ)/t) atTop (𝓝 (center q)) :=
  Fluctuations.proportion (hp.root hq)

theorem Central.kept (hp : Central q x m) (hq : Bias q) :
    ∀ᶠ t in atTop, m t < bar t := by
  filter_upwards [(hp.proportion hq).eventually (Iio_mem_nhds (center_lt hq)),
    eventually_gt_atTop 0] with t ht h
  have hh := (div_lt_iff₀ (by positivity : 0 < (t:ℝ))).mp ht
  exact_mod_cast (show (m t:ℝ) < bar t by linarith [bar_gt t])

end

end Collatz.Fluctuations
