module

public import Weights.Interfaces
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-! A Bernoulli law of positive mass on the surviving set gives
both the limiting gain and the mass of typical cylinders. -/

@[expose] public section

namespace Collatz.Weights

open B2 Histories Rates MeasureTheory ProbabilityTheory
open Finset Filter Real
open scoped Topology ENNReal NNReal Classical

noncomputable section

variable {q s c : ℝ} {z : Ω} {n : ℕ}

def rate (q : ℝ) := log 3 - log 2 / q

def binaryEntropy (q : ℝ) := -(q*log q+(1-q)*log (1-q))/log 2

def rateLevel (a c : ℝ) := address '' {z | z ∈ remains c ∧
  Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 a)}

def rateUpper (a : ℝ) := address '' {z | z ∈ remains 0 ∧
  a ≤ limsup (fun n : ℕ => X z n / n) atTop}

def frequency (z : Ω) (n : ℕ) : ℝ := (count (takeBits n z) : ℝ) / n

lemma entropy_pos (hq : Bias q) : 0 < binaryEntropy q := by
  exact div_pos (neg_pos.mpr (add_neg
    (mul_neg_of_pos_of_neg hq.1 (log_neg hq.1 hq.2))
    (mul_neg_of_pos_of_neg hq.compl.1 (log_neg hq.compl.1 hq.compl.2)))) log2pos

lemma rate_pos (hq : Rates.slope < q) : 0 < rate q := by
  rw [rate, sub_pos, div_lt_iff₀ (slope_bias.1.trans hq),mul_comm]
  exact (div_lt_iff₀ log3pos).mp hq

theorem frequency_ae (hq : Bias q) :
    ∀ᵐ z ∂coins hq, Tendsto (frequency z) atTop (𝓝 q) := by
  let f : Bool → ℝ := fun b => b.toNat
  let Y (i : ℕ) (z : Ω) := f (z i)
  have mf : Measurable f := measurable_of_finite _
  have me (i : ℕ) : MeasurePreserving (Function.eval i) (coins hq) (coin hq) :=
    measurePreserving_eval_infinitePi (fun _ => coin hq) i
  have hint : Integrable (Y 0) (coins hq) := by
    apply Integrable.of_bound (mf.comp (me 0).measurable).aestronglyMeasurable 1
    filter_upwards with z
    change ‖((z 0).toNat:ℝ)‖ ≤ 1
    cases z 0 <;> norm_num
  have hInd : iIndepFun Y (coins hq) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin hq) (X := fun _ => f) (fun _ => mf)
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) (coins hq) (coins hq) := by
    apply IdentDistrib.comp (u := f) _ mf
    exact ⟨(me i).measurable.aemeasurable,(me 0).measurable.aemeasurable,
      (me i).map_eq.trans (me 0).map_eq.symm⟩
  have hmean : ∫ z, Y 0 z ∂coins hq = q := by
    change ∫ z, f (Function.eval 0 z) ∂coins hq = q
    rw [← integral_map (me 0).measurable.aemeasurable mf.aestronglyMeasurable,
      (me 0).map_eq,coin,integral_bernoulliMeasure]
    simp [f]
  have hh := strong_law_ae_real Y hint (fun _ _ hij => hInd.indepFun hij) hid
  rw [hmean] at hh
  filter_upwards [hh] with z hz
  apply hz.congr'
  filter_upwards with n
  unfold frequency count ones
  rw [Nat.cast_sum]
  apply congrArg (fun x : ℝ => x/n)
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi,takeBits,f,Y]

lemma log_wt (hq : Bias q) (w : Bits n) :
    log (wt q w) = -binaryEntropy q*log 2*n +
      (log q-log (1-q)) * (count w-q*n) := by
  have ha := hq.1
  have hb : 0 < 1-q := hq.compl.1
  rw [wt,log_mul (by positivity) (by positivity),log_pow, log_pow,Nat.cast_sub (count_le _)]
  rw [binaryEntropy,neg_mul,div_mul_cancel₀ _ log2pos.ne']
  ring

lemma typical_mass (hq : Bias q) (h : Tendsto (frequency z) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => log (wt q (takeBits n z)) / n) atTop
      (𝓝 (-binaryEntropy q*log 2)) := by
  have hh := tendsto_const_nhds (x := -binaryEntropy q*log 2) |>.add
    ((h.sub_const q).const_mul (log q-log (1-q)))
  simp only [sub_self,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [log_wt hq,frequency]
  field_simp

lemma typical_gain (hz : z ∈ remains c) (hc : 0 ≤ c) (hq : Bias q)
    (h : Tendsto (frequency z) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 (rate q)) := by
  have hu := h.comp (stamp_top hz hc)
  have ht := tendsto_const_nhds (x := log 3) |>.sub
    (tendsto_const_nhds (x := log 2) |>.div hu hq.1.ne')
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : count (takeBits (stamp z n) z) = n := (stamp_hit hz hc hn).1.1
  simp only [Pi.div_apply,Function.comp_apply,frequency,hs,X,div_div_eq_mul_div]
  field_simp

lemma typical_decay (hq : Bias q) (h : Tendsto (frequency z) atTop (𝓝 q))
    (ht : s < binaryEntropy q) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ n in atTop, K*wt q (takeBits n z) ≤ price s ^ n := by
  have h₀ := (tendsto_const_div_atTop_nhds_zero_nat (log K)).add (typical_mass hq h)
  rw [zero_add] at h₀
  have he := h₀.eventually_lt_const (show -binaryEntropy q*log 2 < -s*log 2 from
    mul_lt_mul_of_pos_right (neg_lt_neg ht) log2pos)
  filter_upwards [he,eventually_gt_atTop 0] with n hn ht'
  have hp : 0 < (n:ℝ) := by exact_mod_cast ht'
  rw [price_pow,← log_le_iff_le_exp (mul_pos hk (wt_pos hq _)), log_mul hk.ne' (wt_pos hq _).ne']
  rw [← add_div,div_lt_iff₀ hp] at hn
  exact hn.le

theorem rate_mass (hq : Bias q) (hc : 0 ≤ c) (hr : 0 < (coins hq).real (remains c))
    (hs : 0 < s) (ht : s < binaryEntropy q) :
    Measure.hausdorffMeasure s (rateLevel (rate q) c) = ∞ := by
  let ν := cond (coins hq) (remains c)
  have hpν : IsProbabilityMeasure ν := cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp hr.ne')
  have hf : ∀ᵐ z ∂ν, Tendsto (frequency z) atTop (𝓝 q) :=
    Measure.AbsolutelyContinuous.ae_le cond_absolutelyContinuous (frequency_ae hq)
  have hz : ∀ᵐ z ∂ν, z ∈ remains c := by
    rw [ae_iff]
    have hh : remains c ∩ {z | z ∉ remains c} = ∅ := by ext; simp
    rw [show ν = cond (coins hq) (remains c) from rfl,cond_apply (remains.meas _),hh,
      measure_empty,mul_zero]
  have hA : ∀ᵐ z ∂ν, address z ∈ rateLevel (rate q) c := by
    filter_upwards [hz,hf] with z hz' hf'
    exact ⟨z,⟨hz',typical_gain hz' hc hq hf'⟩,rfl⟩
  apply mass_lower (g := fun r => r^s) hA
  · apply (power_zero hs).congr'
    filter_upwards with n
    rw [power_cost hs.le,price_pow,bitLog]
    ring_nf
  intro M hm
  filter_upwards [hf] with z h
  filter_upwards [typical_decay hq h ht (div_pos hm hr)] with n hn
  have hu := measureReal_mono (μ := coins hq) (Set.inter_subset_right (s := remains c)
    (t := cyl (takeBits n z)))
  rw [cyl_mass] at hu
  rw [power_cost hs.le]
  apply ENNReal.ofReal_le_ofReal
  have he (A : Set Ω) : ν.real A =
      (coins hq).real (remains c ∩ A) / (coins hq).real (remains c) := by
    rw [measureReal_def,show ν = cond (coins hq) (remains c) from rfl,cond_apply (remains.meas _),
      ENNReal.toReal_mul, ENNReal.toReal_inv,div_eq_inv_mul]
    rfl
  rw [he,← mul_div_assoc, ← div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_left hu (div_pos hm hr).le).trans hn

theorem rate_level_lower (hq : Bias q) (hc : 0 ≤ c) (hr : 0 < (coins hq).real (remains c)) :
    ENNReal.ofReal (binaryEntropy q) ≤ dimH (rateLevel (rate q) c) := by
  by_contra! h
  obtain ⟨r,hr',ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hp : 0 < r := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hr')
  rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top,ENNReal.coe_toReal] at ht
  exact hr'.not_ge (le_dimH_of_hausdorffMeasure_eq_top (d := r)
    (rate_mass hq hc hr (by exact_mod_cast hp) ht))

end
end Collatz.Weights
