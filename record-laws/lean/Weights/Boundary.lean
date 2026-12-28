module

public import Weights.Rising

/-! Unconditional bounds for paths whose logarithmic gains are not too negative.
A logarithmic allowance for losses still gives zero critical measure. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory Measure
open scoped ENNReal

def allowance (n : ℕ) := log ((n:ℝ)+1) / (2*p)

def nearGain (b : ℝ) := address '' {z | z ∈ remains 0 ∧
  ∃ᶠ n in atTop, -(b*n) - allowance n ≤ X z n}

def upperGain := address '' {z | z ∈ remains 0 ∧
  ∀ b : ℝ, 0 < b → ∃ᶠ n in atTop, -(b*n) ≤ X z n}

def gainCost (b : ℝ) := theta + p*b/(log 3+b)

variable {n : ℕ} {z : Ω} {s t b : ℝ}

lemma allowance_nn (n : ℕ) : 0 ≤ allowance n :=
  div_nonneg (log_nonneg (by simp)) (by have := p_bias.1; positivity)

lemma allowance_sum (ht : t < p) :
    Summable (fun n => exp (t * allowance n) * Bridge.decay n) := by
  have hp := p_bias.1
  have he : t/(2*p) < (1:ℝ)/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h := (Real.summable_nat_rpow (p := t/(2*p)-3/2)).mpr (by linarith)
  apply ((summable_nat_add_iff 1).mpr h).congr
  intro n
  simp only [Nat.cast_add,Nat.cast_one,Bridge.decay,rt,allowance]
  rw [Real.sqrt_eq_rpow,← rpow_mul_natCast (by positivity),rpow_sub (by positivity),
    rpow_def_of_pos (by positivity) (t/(2*p)),mul_one_div]
  congr 2
  · ring
  · norm_num

lemma gainCost_pos (hb : 0 ≤ b) : 0 < gainCost b :=
  add_pos_of_pos_of_nonneg theta_pos
    (div_nonneg (mul_nonneg p_bias.1.le hb) (add_nonneg log3pos.le hb))

lemma gain_price (hb : 0 ≤ b) (ht : 0 < t) (hu : t < p)
    (hg : -(b*n) - allowance n ≤ X z n) :
    price (gainCost b) ^ (stamp z n+1) ≤ exp (t * allowance n) *
      (price theta ^ stamp z n * exp (t * X z n)) := by
  have h : -(b / (log 3+b) * ((stamp z n:ℝ)*log 2)) ≤ X z n + allowance n := by
    rw [div_mul_eq_mul_div, ← neg_div,div_le_iff₀ (add_pos_of_pos_of_nonneg log3pos hb)]
    unfold X at hg ⊢
    linarith only [mul_le_mul_of_nonneg_left hg log3pos.le,mul_nonneg hb (allowance_nn n)]
  have hm := mul_le_mul_of_nonneg_left h ht.le
  have ha := div_nonneg hb (add_nonneg log3pos.le hb)
  have hu' := mul_le_mul_of_nonneg_right hu.le
    (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg (stamp z n)) log2pos.le))
  apply (pow_le_pow_of_le_one (price_pos _).le (price_lt (gainCost_pos hb)).le (Nat.le_succ _)).trans
  rw [price_pow,price_pow,← exp_add,← exp_add,exp_le_exp,gainCost,mul_div_assoc]
  linarith only [hm,hu']

theorem nearGain_null (hb : 0 ≤ b) :
    hausdorffMeasure (gainCost b) (nearGain b) = 0 := by
  obtain ⟨s,hs,hu,h⟩ := below_tilt
  have hp : s-theta < p := by linarith [critical_eq]
  apply weighted_null h (fun r => r ^ gainCost b)
    _ (fun _ => (exp_pos _).le) (allowance_sum hp)
  rintro _ ⟨z,⟨hz,ho⟩,rfl⟩
  refine ⟨z,rfl,hz,ho.mono fun n hn => ?_⟩
  rw [power_cost (gainCost_pos hb).le]
  exact ENNReal.ofReal_le_ofReal (gain_price hb (sub_pos.mpr hs) hp hn)

lemma nearGain_dimension_le (hb : 0 ≤ b) :
    dimH (nearGain b) ≤ ENNReal.ofReal (gainCost b) := by
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg (gainCost_pos hb).le]
  exact dimH_le_of_hausdorffMeasure_ne_top (s := nearGain b) (d := ⟨_,(gainCost_pos hb).le⟩)
    ((nearGain_null hb).trans_ne ENNReal.zero_ne_top)

lemma upperGain_sub (hb : 0 < b) : upperGain ⊆ nearGain b := by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  exact ⟨z,⟨hz,(h b hb).mono (fun n hn => (sub_le_self _ (allowance_nn n)).trans hn)⟩,rfl⟩

theorem upperGain_dimension : dimH upperGain = ENNReal.ofReal theta := by
  obtain ⟨c,hc,he,_⟩ := rising_dimension
  apply le_antisymm
  · have h : ContinuousAt gainCost 0 := by
      unfold gainCost
      have := log3pos
      fun_prop (disch := positivity)
    have hu : Tendsto gainCost (𝓝[>] (0:ℝ)) (𝓝 theta) := by
      simpa only [gainCost,mul_zero,zero_div,add_zero] using h.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    apply ge_of_tendsto (ENNReal.tendsto_ofReal hu)
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (dimH_mono (upperGain_sub hb)).trans (nearGain_dimension_le (le_of_lt hb))
  · rw [← he]
    apply dimH_mono
    apply (rising_higher hc.le).trans
    rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    refine ⟨z,⟨hz,fun b hb => h.mono fun n hn => ?_⟩,rfl⟩
    exact le_trans (neg_nonpos.mpr (by positivity)) hn

theorem logarithmic_boundary : dimH (nearGain 0) = ENNReal.ofReal theta ∧
    hausdorffMeasure theta (nearGain 0) = 0 := by
  have hp : gainCost 0 = theta := by simp [gainCost]
  refine ⟨le_antisymm (hp ▸ nearGain_dimension_le (b := 0) le_rfl) ?_,?_⟩
  · obtain ⟨c,hc,he,_⟩ := rising_dimension
    rw [← he]
    apply dimH_mono
    apply (rising_higher hc.le).trans
    rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    refine ⟨z,⟨hz,h.mono fun n hn => ?_⟩,rfl⟩
    simpa only [zero_mul,neg_zero] using (sub_le_self (0:ℝ) (allowance_nn n)).trans hn
  rw [← hp]
  exact nearGain_null le_rfl

theorem upperGain_eq :
    upperGain = address '' {z | z ∈ remains 0 ∧
      0 ≤ limsup (fun n : ℕ => X z n / n) atTop} := by
  unfold upperGain
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hz
  let f (n : ℕ) := X z n / n
  have H : ∀ᶠ n in atTop, (log 3 - 3*log 2 ≤ f n ∧ f n ≤ log 3) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : (stamp z n:ℝ) ≤ 3 * n := by exact_mod_cast (stamp_range hz le_rfl hn).2.le
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [show f n = X z n / n from rfl,le_div_iff₀ hp,div_le_iff₀ hp,X]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hu log2pos.le,
      mul_nonneg (Nat.cast_nonneg (stamp z n)) log2pos.le]
  constructor
  · intro h
    by_contra! ha
    change limsup f atTop < 0 at ha
    have hh : ∃ᶠ n in atTop, -(-limsup f atTop / 2) ≤ f n := by
      apply ((h _ (by linarith : 0 < -limsup f atTop / 2)).and_eventually
        (eventually_gt_atTop 0)).mono
      intro n hn
      rw [show f n = X z n / n from rfl,le_div_iff₀ (by exact_mod_cast hn.2 : 0 < (n:ℝ)),neg_mul]
      exact hn.1
    linarith only [ha,le_limsup_of_frequently_le hh
      (isBoundedUnder_of_eventually_le (H.mono fun _ h' => h'.2))]
  intro h b hb
  have hh : ∃ᶠ n in atTop, -b < f n :=
    frequently_lt_of_lt_limsup
      (isBoundedUnder_of_eventually_ge (H.mono fun _ h' => h'.1)).isCoboundedUnder_le
      ((neg_lt_zero.mpr hb).trans_le h)
  apply (hh.and_eventually (eventually_gt_atTop 0)).mono
  intro n hn
  rw [← neg_mul]
  exact (le_div_iff₀ (by exact_mod_cast hn.2 : 0 < (n:ℝ))).mp hn.1.le

def largeGain (b : ℝ) :=
  address '' {z | z ∈ remains 0 ∧ ∃ᶠ n in atTop, b*n ≤ X z n}

def largeLoss (b : ℝ) :=
  address '' {z | z ∈ remains 0 ∧ ∃ᶠ n in atTop, X z n ≤ -(b*n)}

theorem linear_drop {E : Set Two} (h : Law s (orderAt s)) (hb : 0 < b)
    (he : ∀ y ∈ E, ∃ z, y = address z ∧ z ∈ remains 0 ∧
      ∃ᶠ n in atTop, b*n ≤ (s-theta)*X z n) :
    dimH E < ENNReal.ofReal theta := by
  let a := min (theta/2) (b/(3*log 2))
  have hl := log2pos
  have ht := theta_pos
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hu : 0 < theta-a := by linarith [show a ≤ theta/2 from min_le_left _ _]
  have hv : a*(3*log 2) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have null : hausdorffMeasure (theta-a) E = 0 := by
    apply cheap_null h (fun r => r^(theta-a))
    intro y hy
    obtain ⟨z,rfl,hz,hg⟩ := he y hy
    refine ⟨z,rfl,hz,(hg.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_⟩
    rw [power_cost hu.le]
    apply ENNReal.ofReal_le_ofReal
    apply (pow_le_pow_of_le_one (price_pos _).le (price_lt hu).le (Nat.le_succ _)).trans
    rw [price_pow,price_pow,← exp_add, exp_le_exp]
    have hh : (stamp z n:ℝ) ≤ 3*n := by exact_mod_cast (stamp_range hz le_rfl hn.2).2.le
    linarith only [hn.1,mul_le_mul_of_nonneg_left hh (mul_pos ha hl).le,
      mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_ofReal_iff ht |>.mpr (sub_lt_self _ ha))
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hu.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (s := E) (d := ⟨_,hu.le⟩)
    (null.trans_ne ENNReal.zero_ne_top)

theorem largeGain_dimension (hb : 0 < b) : dimH (largeGain b) < ENNReal.ofReal theta := by
  obtain ⟨s,hs,h⟩ := mild_tilt
  apply linear_drop h (mul_pos (sub_pos.mpr hs) hb)
  rintro _ ⟨z,⟨hz,hg⟩,rfl⟩
  refine ⟨z,rfl,hz,hg.mono fun n hn => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hs.le)

theorem largeLoss_dimension (cert : Grid.Certificate) (hb : 0 < b) :
    dimH (largeLoss b) < ENNReal.ofReal theta := by
  obtain ⟨ε,he,_,h⟩ := left_law cert
  have hu : theta-ε < critical := by linarith [critical_eq,p_bias.1]
  apply linear_drop (h _ le_rfl hu) (mul_pos he hb)
  rintro _ ⟨z,⟨hz,hg⟩,rfl⟩
  refine ⟨z,rfl,hz,hg.mono fun n hn => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hn he.le]

end
end Collatz.Weights
