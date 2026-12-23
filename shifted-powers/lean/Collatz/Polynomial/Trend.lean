module

public import Collatz.Local.Series
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real

variable {x y : ℕ → ℝ} {a b : ℝ}

/-- A first-order asymptotic, allowing arbitrary sublinear error. -/
def Trend (x : ℕ → ℝ) (a : ℝ) :=
  Tendsto (fun t : ℕ => x t / t) atTop (𝓝 a)

lemma trend_id : Trend (fun t => (t:ℝ)) 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (div_self (by positivity : (t:ℝ) ≠ 0)).symm

lemma trend_const (a : ℝ) : Trend (fun _ => a) 0 := tendsto_const_div_atTop_nhds_zero_nat _

theorem Trend.add (hx : Trend x a) (hy : Trend y b) :
    Trend (fun t => x t + y t) (a+b) := by
  unfold Trend at *
  simpa only [add_div] using hx.add hy

theorem Trend.sub (hx : Trend x a) (hy : Trend y b) :
    Trend (fun t => x t - y t) (a-b) := by
  unfold Trend at *
  simpa only [sub_div] using hx.sub hy

theorem Trend.mul (hx : Trend x a) (c : ℝ) : Trend (fun t => x t*c) (a*c) := by
  unfold Trend at *
  simpa only [mul_div_right_comm] using hx.mul_const c

theorem Trend.const_mul (c : ℝ) (hx : Trend x a) : Trend (fun t => c*x t) (c*a) := by
  unfold Trend at *
  simpa only [mul_div_assoc] using hx.const_mul c

theorem Trend.congr (hx : Trend x a) (h : ∀ᶠ t in atTop, y t = x t) : Trend y a := by
  unfold Trend at *
  exact hx.congr' (h.mono fun _ ht => by simp only [ht])

theorem Trend.squeeze {z : ℕ → ℝ} (hx : Trend x a) (hz : Trend z a)
    (h : ∀ᶠ t in atTop, x t ≤ y t ∧ y t ≤ z t) : Trend y a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hz
    (h.mono fun _ ht => div_le_div_of_nonneg_right ht.1 (by positivity))
    (h.mono fun _ ht => div_le_div_of_nonneg_right ht.2 (by positivity))

lemma Trend.add_const (hx : Trend x a) (b : ℝ) : Trend (fun t => x t + b) a := by
  simpa only [add_zero] using hx.add (trend_const b)

theorem Trend.pos (hx : Trend x a) (ha : 0 < a) : Tendsto x atTop atTop := by
  have ht := Tendsto.atTop_mul_pos ha (tendsto_natCast_atTop_atTop (R := ℝ)) hx
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)

theorem Trend.nat_pos {u : ℕ → ℕ} (hx : Trend (fun t => (u t:ℝ)) a) (ha : 0 < a) :
    Tendsto u atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(hx.pos ha).eventually (eventually_ge_atTop (n:ℝ))] with t ht
  exact_mod_cast ht

theorem Trend.comp {u : ℕ → ℕ} (hx : Trend x a)
    (hu : Trend (fun t => (u t:ℝ)) b) (hb : 0 < b) :
    Trend (fun t => x (u t)) (a*b) := by
  have hg := hu.nat_pos hb
  unfold Trend at *
  apply ((hx.comp hg).mul hu).congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  simp only [Function.comp_apply]
  have : (u t:ℝ) ≠ 0 := by positivity
  field_simp

theorem Trend.eventually_lt (hx : Trend x a) (hy : Trend y b) (h : a < b) :
    ∀ᶠ t in atTop, x t < y t := by
  filter_upwards [(hy.sub hx).pos (sub_pos.mpr h) |>.eventually
    (eventually_gt_atTop 0)] with t ht
  exact sub_pos.mp ht

theorem Trend.decay (hx : Trend x a) (ha : a < 0) :
    Tendsto (fun t => exp (x t)) atTop (𝓝 0) := by
  have ht := (hx.mul (-1)).pos (by linarith)
  simp only [mul_neg_one] at ht
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_iff.mp ht)

theorem Trend.summable (hx : Trend x a) (ha : a < 0) (d : ℕ) :
    Summable (fun k : ℕ => (k:ℝ)^d * exp (x k)) := by
  have hb : a/2 < 0 := by linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one d
    (r := exp (a/2)) (by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]; exact hb)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hx.eventually_lt (trend_id.mul (a/2)) (by linarith))
  rw [← summable_nat_add_iff N] at hs ⊢
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hs
  rw [← exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hN _ (by omega)).le) (by positivity)

lemma Trend.summable_exp (hx : Trend x a) (ha : a < 0) :
    Summable (fun k => exp (x k)) := by simpa using hx.summable ha 0

lemma Trend.summable_sq (hx : Trend x a) (ha : a < 0) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^2 * exp (x k)) := by
  apply ((hx.summable ha 2).add (((hx.summable ha 1).mul_left 2).add
    (hx.summable ha 0))).congr
  intro k
  ring

lemma trend_mul_nat (m : ℕ) : Trend (fun k => ((m*k:ℕ):ℝ)) m := by
  simpa only [Nat.cast_mul,mul_one] using Trend.const_mul (m:ℝ) trend_id

lemma trend_nat_add (b : ℕ) : Trend (fun k => ((k+b:ℕ):ℝ)) 1 := by
  simpa only [Nat.cast_add] using trend_id.add_const b

lemma trend_affine (m b : ℕ) : Trend (fun k => ((m*k+b:ℕ):ℝ)) m := by
  simpa only [Nat.cast_add] using (trend_mul_nat m).add_const b

lemma trend_floor (ha : 0 ≤ a) : Trend (fun t => (⌊a*(t:ℝ)⌋₊:ℝ)) a := by
  have hx : Trend (fun t => a*(t:ℝ)) a := by simpa using Trend.const_mul a trend_id
  refine (hx.add_const (-1)).squeeze hx ?_
  filter_upwards with t
  exact ⟨by linarith [Nat.lt_floor_add_one (a*(t:ℝ))],Nat.floor_le (by positivity)⟩

/-- A one-sided comparison to an exponential, with the sign convention
    that probabilities of rate b become small at all tests a < b. -/
def Light (a : ℝ) (x : ℕ → ℝ) :=
  Tendsto (fun t : ℕ => exp ((t:ℝ)*a) * x t) atTop (𝓝 0)

def Heavy (a : ℝ) (x : ℕ → ℝ) :=
  Tendsto (fun t : ℕ => exp ((t:ℝ)*a) * x t) atTop atTop

lemma Light.add (hx : Light a x) (hy : Light a y) : Light a (fun t => x t + y t) := by
  unfold Light at *
  simpa only [mul_add,add_zero] using hx.add hy

lemma Light.congr (hx : Light a x) (h : ∀ᶠ t in atTop, x t = y t) : Light a y := by
  unfold Light at *
  apply hx.congr'
  filter_upwards [h] with t ht
  rw [ht]

lemma Heavy.mono (hx : Heavy a x) (h : ∀ᶠ t in atTop, x t ≤ y t) : Heavy a y :=
  tendsto_atTop_mono' _ (h.mono (fun _ ht => mul_le_mul_of_nonneg_left ht (exp_pos _).le)) hx

lemma Heavy.exp_lower (hx : Trend x b) (h : 0 < a+b)
    (hl : ∀ᶠ t in atTop, exp (x t) ≤ y t) : Heavy a y := by
  refine Heavy.mono (x := fun t => exp (x t)) ?_ hl
  have ht := ((trend_id.mul a).add hx).pos (by simpa)
  unfold Heavy
  simpa only [Function.comp_def,exp_add] using tendsto_exp_atTop.comp ht

theorem log_limit (h₁ : ∀ a < b, Light a x) (h₂ : ∀ a > b, Heavy a x) :
    Tendsto (fun t : ℕ => -log (x t) / t) atTop (𝓝 b) := by
  have hp : ∀ᶠ t in atTop, 0 < x t := by
    filter_upwards [(show Tendsto _ _ _ from h₂ (b+1) (by linarith)).eventually
      (eventually_gt_atTop 0)] with t ht
    exact pos_of_mul_pos_right ht (exp_pos _).le
  rw [tendsto_order]
  constructor
  · intro a ha
    have hl := h₁ a ha
    unfold Light at hl
    filter_upwards [hl.eventually (Iio_mem_nhds zero_lt_one),hp,eventually_gt_atTop 0] with t ht hx hn
    change exp ((t:ℝ)*a) * x t < 1 at ht
    rw [← exp_log hx,← exp_add,exp_lt_one_iff] at ht
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · intro a ha
    have hh := h₂ a ha
    unfold Heavy at hh
    filter_upwards [hh.eventually (eventually_gt_atTop 1),hp,eventually_gt_atTop 0] with t ht hx hn
    rw [← exp_log hx,← exp_add,one_lt_exp_iff] at ht
    rw [div_lt_iff₀ (by positivity)]
    linarith

lemma exp_cost (n : ℕ) : exp ((n:ℝ)*log 2) = 2^n := by
  rw [exp_nat_mul,exp_log (by norm_num)]

lemma cost_eq (n : ℕ) : (1:ℝ)/2^n = exp (-((n:ℝ)*log 2)) := by
  rw [exp_neg, exp_cost,one_div]

lemma exp_shift (b : ℝ) (k : ℕ) : exp b / 2^k = exp (b - k*log 2) := by
  rw [exp_sub, exp_cost]

lemma Light.of_upper {c : ℝ} (h : a < b)
    (hp : ∀ᶠ t in atTop, 0 ≤ x t)
    (hu : ∀ᶠ t : ℕ in atTop, x t ≤ exp (-(t:ℝ)*b+c)) : Light a x := by
  have hh := ((trend_id.mul (a-b)).add_const c).decay (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hp] with t ht
    exact mul_nonneg (exp_pos _).le ht
  filter_upwards [hu] with t ht
  exact (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)

lemma Heavy.of_lower {c : ℝ} (h : b < a) (hc : 0 < c)
    (hl : ∀ᶠ t : ℕ in atTop, c * (exp (-(t:ℝ)*b) / ((t:ℝ)*√(t:ℝ))) ≤ x t) :
    Heavy a x := by
  have hc' : 1 < exp (a-b) := one_lt_exp_iff.mpr (by linarith)
  have he := tendsto_pow_const_div_const_pow_of_one_lt 2 hc'
  rw [Heavy,tendsto_atTop]
  intro M
  let R₀ := |M|+1
  have hm : 0 < R₀ := by unfold R₀; positivity
  filter_upwards [hl,he.eventually (Iio_mem_nhds (div_pos hc hm)),eventually_ge_atTop 1]
    with t ht ha' hn
  change (t:ℝ)^2 / exp (a-b)^t < c / R₀ at ha'
  rw [div_lt_div_iff₀ (by positivity) hm, ← exp_nat_mul, mul_sub, exp_sub] at ha'
  have hn' : (1:ℝ) ≤ t := by exact_mod_cast hn
  have hs : (t:ℝ)*√(t:ℝ) ≤ (t:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (show √(t:ℝ) ≤ t by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)]) (by positivity)
  apply le_trans (show M ≤ R₀ by unfold R₀; linarith [le_abs_self M])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  rw [neg_mul, exp_neg]
  have ht' : 0 < (t:ℝ) := by positivity
  have hr := (mul_le_mul_of_nonneg_right hs hm.le).trans ha'.le
  field_simp at hr ⊢
  linarith

end

end Collatz.Local
