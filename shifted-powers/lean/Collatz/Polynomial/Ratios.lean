module

public import Collatz.Polynomial.Majorant

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {K e c k t i : ℕ} {f : R[X]} {a x : R} {d : Condition} {β : ℝ}

lemma summable_depth {u : ℕ → ℝ} {b : ℝ} (h : Trend u b) (hb : b < 0)
    (f : R[X]) (a : R) (c e : ℕ) :
    Summable (fun k => poly (indexDepth f a c e k) * exp (u k)) := by
  let M := (mult f a:ℝ) + (c:ℝ) + 2*e + 2
  have hs := (h.summable_sq hb).mul_left (M^2)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro k
    exact mul_nonneg (zero_le_one.trans (poly_one _)) (exp_pos _).le
  intro k
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply pow_le_pow_left₀ (by positivity)
  unfold M indexDepth
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) (mult f a)]

def SummableWeights (f : R[X]) (a : R) (K c e : ℕ) :=
  rate 2 < kappa f a ∧ ∀ i : ℕ, ∃ (g : ℕ → ℝ) (b : ℝ), b < 0 ∧ Trend g b ∧
    ∀ k ≥ K, gain f a c e i slope k ≤ g k

theorem SummableWeights.control (hp : SummableWeights f a K c e) (hc : Charts f a K c e)
    (hf : 0 < f.natDegree) (d : Condition) (i : ℕ) :
    Controlled K (fun k t => (denom d t)⁻¹ * massAt f d (k+1+e) (branch a k i) t) := by
  obtain ⟨g,b,hb,hg,hu⟩ := hp.2 i
  obtain ⟨z,hz,ht⟩ := shell_tail hf a c e hp.1
  rw [max_eq_left rate_pos.le] at ht
  have hs := (((summable_depth hg hb f a c e).mul_left priceBound).add
    ((summable_depth ht hz f a c e).mul_left 4)).div_const (base d * Z slope / 2)
  refine ⟨_,hs,?_⟩
  filter_upwards [denom_pos d, floor_bound d] with t he hw k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_pos.mpr he).le (massAt_nonneg _ _ _ _ _))]
  refine ((hc.chart k hk i).ratio_bound (depth_pos _ _ _ _ _) d he hw).trans ?_
  apply div_le_div_of_nonneg_right _ (half_pos (mul_pos (base_pos d) tilt_slope.odds.1)).le
  let n := indexDepth f a c e k
  change poly n * (priceBound * exp (gain f a c e i slope k) +
    4 * exp (largeCost n (k+1+e))) ≤ priceBound * (poly n * exp (g k)) +
    4 * (poly n * exp (largeCost n (k+1+e)))
  rw [mul_add,mul_left_comm (poly n) priceBound,mul_left_comm (poly n) 4]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (hu k hk)) (zero_le_one.trans (poly_one _))) priceBound_nonneg) _

def HasRatio (f : R[X]) (d : Condition) (n : ℕ) (x : R) :=
  ∃ b, Tendsto (fun t => massAt f d n x t / denom d t) atTop (𝓝 b)

theorem SummableWeights.ratio (hp : SummableWeights f a K c e) (hc : Charts f a K c e)
    (hf : 0 < f.natDegree) (d : Condition) : HasRatio f d K a := by
  have hl (k) (hk : K ≤ k) (i : ℕ) := (hc.chart k hk i).ratio (depth_pos _ _ _ _ _) d
  have h : ∃ b, Tendsto (fun t => (denom d t)⁻¹ * massAt f d K a t) atTop (𝓝 b) := by
    apply sum_charts_exists (G := fun k i t =>
      (denom d t)⁻¹ * massAt f d (k+1+e) (branch a k i) t)
      (fun t => scaled_layers f d K e a t _) _ (hp.control hc hf d)
    intro k hk i
    exact ⟨_,by simpa only [div_eq_inv_mul] using hl k hk i⟩
  simpa only [HasRatio,div_eq_inv_mul] using h

theorem Charts.strict_weights (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (ha : Admissible (f.eval a)) (h : Frequency (f.eval a) β)
    (ht : threshold β < kappa f a) : SummableWeights f a K c e := by
  refine ⟨(threshold_lower (h.lower ha)).trans_lt ht,fun i => ?_⟩
  rw [threshold_eq] at ht
  exact ⟨_,_,mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (mult_pos hf a)) (sub_neg.mpr ht),
    hc.gain_trend hf h slope_bias i,fun _ _ => le_rfl⟩

lemma threshold_one : threshold 1 = log (2*slope) := by
  rw [threshold_eq,score,one_mul,sub_self,zero_mul,add_zero]

lemma threshold_square : threshold 1 < log 2 / 2 := by
  have hp := slope_bias.1
  have he := (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp geometric_square.2
  rw [one_mul] at he
  have hh := log_lt_log (by positivity) he
  rw [log_pow,Nat.cast_ofNat] at hh
  rw [threshold_one]
  linarith

theorem simple_weights (hf : 0 < f.natDegree) (hm : mult f a = 2) (K c e : ℕ) :
    SummableWeights f a K c e := by
  have hl : threshold 1 < kappa f a := by
    simpa only [kappa,hm,Nat.cast_ofNat] using
      (show threshold 1 < log 2 / 2 by exact threshold_square)
  refine ⟨(threshold_lower slope_bias.2.le).trans_lt hl,fun i => ?_⟩
  have hs := ((depth_trend f a c e).mul (threshold 1)).sub
    ((trend_nat_add (1+e)).mul (log 2))
  have hn : (mult f a:ℝ) * threshold 1 - 1*log 2 < 0 := by
    have hh := mul_lt_mul_of_pos_left hl
      (Nat.cast_pos.mpr (mult_pos hf a) : (0:ℝ) < mult f a)
    rw [kappa_mul hf] at hh
    linarith
  refine ⟨_,_,hn,hs,fun k _ => ?_⟩
  rw [gain,charge,credit,threshold_eq,linear_score slope_bias,one_mul,add_assoc k,mul_add]
  exact sub_le_sub (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (weight_le _ _))
      (odds_nonneg slope_bias tilt_slope.1.le)) _) le_rfl

lemma hasRatio_of_local (h : ∀ x, ∃ k, HasRatio f d k x) : HasRatio f d 0 0 := by
  apply subdivision (G := HasRatio f d) _ _ h
  · intro k x y hxy hx
    have he : massAt f d k x = massAt f d k y :=
      funext fun _ => avg_repr (reads_poly _ _ _) hxy
    unfold HasRatio
    rw [← he]
    exact hx
  intro k x h1 h2
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  refine ⟨b+c,(hb.add hc).congr (fun t => ?_)⟩
  rw [← add_div]
  exact congrArg (· / denom d t) (avg_split (reads_poly _ _ _) k x).symm

theorem hasRatio_pos {b : ℝ}
    (hr : Tendsto (fun t => massAt f d 0 0 t / denom d t) atTop (𝓝 b))
    (hx : x ∉ Critical f) (hg : d = safe → Admissible (f.eval x)) : 0 < b := by
  obtain ⟨k,n,hn,hz⟩ := regular hx
  have hu : Usable d (f.eval x) n := fun hd => hg hd n
  refine (jointCoeff_pos hn hu k).trans_le
    (le_of_tendsto_of_tendsto (hz.ratio hn d) hr ?_)
  filter_upwards [denom_pos d] with t ht
  exact div_le_div_of_nonneg_right (massAt_root _ _ _ _ _) ht.le

theorem safe_ratio (hf : 0 < f.natDegree) (hr : (regularSet f).Nonempty)
    {b : R → ℝ} (hb : Frequencies f b) (h : ∀ a ∈ active f, threshold (b a) < kappa f a) :
    ∃ C > 0, Tendsto (fun t => massAt f safe 0 0 t / survival 2 t) atTop (𝓝 C) := by
  have hu : HasRatio f safe 0 0 := by
    apply hasRatio_of_local
    intro a
    by_cases ha : Admissible (f.eval a)
    · by_cases hx : a ∈ Critical f
      · have he : a ∈ active f := ⟨hx,ha⟩
        obtain ⟨K,c,e,hc⟩ := charts hf a
        exact ⟨K,(hc.strict_weights hf ha (hb a he) (h a he)).ratio hc hf safe⟩
      obtain ⟨k,n,hn,hz⟩ := regular hx
      exact ⟨k,_,hz.ratio hn safe⟩
    obtain ⟨n,hn⟩ := nonadmissible ha
    exact ⟨n,0,tendsto_const_nhds.congr' (hn.mono fun t ht => by simp only [ht,zero_div])⟩
  obtain ⟨C,hC⟩ := hu
  obtain ⟨a,hx,ha⟩ := hr
  exact ⟨C,hasRatio_pos hC hx (fun _ => ha),hC⟩

theorem high_ratio (hf : 0 < f.natDegree) (hm : ∀ a ∈ Critical f, mult f a = 2) :
    ∃ C > 0, Tendsto (fun t => massAt f high 0 0 t / endpoint 2 t) atTop (𝓝 C) := by
  have hu : HasRatio f high 0 0 := by
    apply hasRatio_of_local
    intro a
    by_cases hx : a ∈ Critical f
    · obtain ⟨K,c,e,hc⟩ := charts hf a
      exact ⟨K,(simple_weights hf (hm a hx) K c e).ratio hc hf high⟩
    obtain ⟨k,n,hn,hz⟩ := regular hx
    exact ⟨k,_,hz.ratio hn high⟩
  obtain ⟨C,hC⟩ := hu
  obtain ⟨K,c,e,hc⟩ := charts hf 0
  exact ⟨C,hasRatio_pos hC (hc.regular K le_rfl 0 _ (.refl ..)) (by simp),hC⟩

/-- The strict reverse inequalities give the survival profile of squares. -/
theorem strict_ratio {p : ℤ[X]} (hp : Starts p) (hr : (regularSet (lift2 p)).Nonempty)
    {b : R → ℝ} (hb : Frequencies (lift2 p) b)
    (h : ∀ a ∈ active (lift2 p), threshold (b a) < kappa (lift2 p) a) :
    ∃ C > 0, Tendsto (fun t => actual p safe t / survival 2 t) atTop (𝓝 C) := by
  obtain ⟨C,hC,ht⟩ := safe_ratio hp.nonconstant hr hb h
  exact ⟨C,hC,ht.congr' (hp.transfer.mono (fun _ he => by simp only [he safe]))⟩

/-- Endpoint comparison requires no limiting frequencies. -/
theorem simple_endpoint {p : ℤ[X]} (hp : Starts p)
    (hm : ∀ a ∈ Critical (lift2 p), mult (lift2 p) a = 2) :
    ∃ C > 0, Tendsto (fun t => actual p high t / endpoint 2 t) atTop (𝓝 C) := by
  obtain ⟨C,hC,ht⟩ := high_ratio hp.nonconstant hm
  exact ⟨C,hC,ht.congr' (hp.transfer.mono (fun _ he => by simp only [he high]))⟩

end

end Collatz.Local
