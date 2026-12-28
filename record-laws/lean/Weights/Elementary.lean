module

public import Weights.Interfaces

/-! A quantitative bound obtained by separating long and short durations.
It does not require a table, a result on digits or a numerical value of the
width in the left neighbourhood of the transition. -/

@[expose] public section

namespace Collatz.Weights
open B2 Histories Rates MeasureTheory
open Finset Filter Function Real
open scoped Topology ENNReal NNReal Classical

noncomputable section

def elementaryBound : ℝ := critical/(1+p)

lemma labels_card (n : ℕ) : (labels n).card ≤ 3^n := by
  rw [← card_range (3^n)]
  exact card_le_card_of_injOn (fun x => U^[n] x % 3^n)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)))
    (fun _ hx _ hy h => unique_record_class hx hy h)

set_option maxRecDepth 3500 in
lemma p_lower : 20/41 < p := by
  have ha : 0 < Rates.slope := slope_bias.1
  have hb : 0 < 1-Rates.slope := slope_bias.compl.1
  have hu : (630929752:ℝ)/369070248 < Rates.slope/(1-Rates.slope) := by
    rw [lt_div_iff₀ hb]
    linarith only [Grid.width.1]
  have hv : (3:ℝ)^20 < (Rates.slope/(1-Rates.slope))^41 :=
    lt_of_lt_of_le (by norm_num : (3:ℝ)^20 < ((630929752:ℝ)/369070248)^41)
      (pow_le_pow_left₀ (by norm_num) hu.le _)
  have h := log_lt_log (by positivity) hv
  rw [log_pow,log_pow,log_div ha.ne' hb.ne'] at h
  push_cast at h
  rw [p,lt_div_iff₀ log3pos,P]
  linarith only [h]

set_option maxRecDepth 3500 in
lemma critical_upper : critical < 151/105 := by
  have hg : 0 < 1-Rates.slope := slope_bias.compl.1
  have h := Grid.width.2
  norm_num [Grid.pu,Grid.den] at h
  have hu : (369070245:ℝ)/10^9 ≤ 1-Rates.slope := by linarith only [h]
  have hv : (1:ℝ) < (1-Rates.slope)^105*2^151 := by
    have e : (1:ℝ) < ((369070245:ℝ)/10^9)^105*2^151 := by norm_num
    exact e.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hu 105) (by positivity))
  have ht := log_pos hv
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at ht
  push_cast at ht
  rw [critical,div_lt_iff₀ log2pos]
  linarith only [ht]

theorem elementaryBound_lt : elementaryBound < 29/30 := by
  rw [elementaryBound, div_lt_iff₀ (by linarith [p_lower])]
  linarith only [p_lower,critical_upper]

lemma elementaryBound_lt_one : elementaryBound < 1 := by
  linarith only [elementaryBound_lt]

lemma price_split {s u t : ℝ} (ht : 0 < t) (htu : t ≤ u) (hts : t ≤ s)
    (a : ℝ) (k : ℕ) :
    price u ^ k ≤ exp (-t*a) + exp (-t*a) * exp (s*a) * price s ^ k := by
  rw [price_pow,price_pow]
  have hn : 0 ≤ log 2 * (k:ℝ) := mul_nonneg log2pos.le (by positivity)
  by_cases ha : a ≤ log 2 * (k:ℝ)
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left ha ht.le, mul_le_mul_of_nonneg_right htu hn]
  refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right htu hn,
    mul_le_mul_of_nonneg_right hts (sub_nonneg.mpr ((not_le.mp ha).le))]

lemma split_duration {s u t : ℝ} (ht : 0 < t) (htu : t ≤ u) (hts : t ≤ s)
    (a : ℝ) (n : ℕ) :
    Z u 0 n ≤ exp (-t*a)*exp (log 3*n) + exp (-t*a)*exp (s*a)*Z s 0 n := by
  simp only [Z,selected_zero]
  apply le_trans (sum_le_sum (s := labels n)
    fun x _ => price_split ht htu hts a (dur n x))
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const,nsmul_eq_mul]
  apply add_le_add_left
  rw [mul_comm, mul_comm (log 3),exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 3)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact_mod_cast labels_card n

lemma left_exponential {s : ℝ} (H : Law s (orderAt s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Z s 0 n ≤ C * scaleAt s n := by
  obtain ⟨_,_,C,_,_,hC,h⟩ := H
  apply global_bound (g := scaleAt s) (fun n => exp_pos _) hC
  filter_upwards [h] with n hn
  apply hn.1.2.2.trans
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  apply mul_le_of_le_one_right (exp_pos _).le
  exact (decay_antitone (Nat.zero_le n)).trans (by simp [Bridge.decay,rt])

lemma by_length {s t : ℝ} (hs : theta < s) (ht : t ≤ s)
    (hle : s/(1+s-theta) < t) (H : Law s (orderAt s)) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ u : ℝ, t ≤ u → ∀ n : ℕ, Z u 0 n ≤ C * exp (n*(-d)) := by
  obtain ⟨C,hC,h⟩ := left_exponential H
  have h₁ : 0 < 1+s-theta := by linarith
  have hs' := theta_pos.trans hs
  have ht' : 0 < t := (div_pos hs' h₁).trans hle
  let R := (1+s-theta)*log 3/s
  have hR : s*R=(1+s-theta)*log 3 := mul_div_cancel₀ _ hs'.ne'
  have h₀ : log 3 < t*R := by
    rw [div_lt_iff₀ h₁] at hle
    dsimp [R]
    rw [← mul_div_assoc, lt_div_iff₀ hs']
    linarith only [mul_lt_mul_of_pos_right hle log3pos]
  refine ⟨t*R-log 3,1+C,sub_pos.mpr h₀,by positivity,?_⟩
  intro u hu n
  apply (split_duration ht' hu ht (R*n) n).trans
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h n) (by positivity)))
  have h₃ : exp (-t*(R*n))*exp (s*(R*n))*scaleAt s n =
      exp (n * -(t*R-log 3)) := by
    rw [scaleAt,← exp_add, ← exp_add]
    apply congrArg
    rw [← mul_assoc s, hR]
    ring
  have h₄ : exp (-t*(R*n))*exp (log 3*n) = exp (n * -(t*R-log 3)) := by
    rw [← exp_add]
    apply congrArg
    ring
  rw [h₄,add_mul,one_mul,← h₃]
  exact le_of_eq (by ring)

theorem duration_exponential :
    ∃ s₀ d C : ℝ, theta < s₀ ∧ s₀ < elementaryBound ∧ 0 < d ∧ 0 < C ∧
      ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, Z s 0 n ≤ C*exp (n*(-d)) := by
  obtain ⟨s,hs,hc,H⟩ := below_tilt
  have hz : 0 < s := theta_pos.trans hs
  have hp := theta_lt_one
  have h₁ : 0 < 1+s-theta := by linarith
  have h₂ : 0 < 1+p := by linarith [p_bias.1]
  have hd : theta < s/(1+s-theta) := by
    rw [lt_div_iff₀ h₁]
    nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hp)]
  have hm : s/(1+s-theta) < min elementaryBound s := by
    apply lt_min
    · rw [elementaryBound,div_lt_div_iff₀ h₁ h₂,critical_eq]
      rw [critical_eq] at hc
      nlinarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hp)]
    rw [div_lt_iff₀ h₁]
    nlinarith only [mul_pos hz (sub_pos.mpr hs)]
  obtain ⟨t,ht,ht'⟩ := exists_between hm
  obtain ⟨d,C,hD,hC,h⟩ := by_length hs (lt_min_iff.mp ht').2.le ht H
  exact ⟨t,d,C,hd.trans ht,(lt_min_iff.mp ht').1,hD,hC,h⟩

theorem elementary_laws : ∃ s₀ d C : ℝ, theta < s₀ ∧ s₀ < elementaryBound ∧
    0 < d ∧ 0 < C ∧ ∀ s : ℝ, s₀ ≤ s →
      (∀ n : ℕ, Z s 0 n ≤ C * exp (n*(-d))) ∧
      Summable (Z s 0) ∧ Summable (invLabel s) ∧ Summable (topLabel s) ∧
      Measure.hausdorffMeasure s tree = 0 ∧
      Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) ∧
      Summable (fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s|) ∧
      Summable (fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-s)) ∧
      Tendsto (fun n => ∑' x, weightedChange s n x) atTop (𝓝 0) := by
  obtain ⟨s₀,d,C,ht,h₀,hd,hC,H⟩ := duration_exponential
  refine ⟨s₀,d,C,ht,h₀,hd,hC,?_⟩
  intro s hs
  have hZ : Summable (Z s 0) := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd)).mul_left C)
    filter_upwards with n
    rw [Real.norm_of_nonneg (show 0 ≤ Z s 0 n from sum_nonneg fun _ _ => price_nn _ _)]
    exact H _ hs n
  have hp := (theta_pos.trans ht).trans_le hs
  obtain ⟨ha,hb⟩ := inverse_of_Z hp hZ
  exact ⟨H s hs,hZ,ha,hb,null_of_Z hp hZ,mass_convergence_of_sum hb hp,variation_of_sum hb hp,
    set_variation_of_sum ha,support_of_sum ha⟩

theorem dimension_elementary : dimH tree < ENNReal.ofReal elementaryBound := by
  obtain ⟨s,_,_,ht,hu,_,_,h⟩ := elementary_laws
  apply lt_of_le_of_lt _ ((ENNReal.ofReal_lt_ofReal_iff ((theta_pos.trans ht).trans hu)).mpr hu)
  have hs := theta_pos.trans ht
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hs.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (s := tree) (d := ⟨s,hs.le⟩)
    ((h s le_rfl).2.2.2.2.1.trans_ne ENNReal.zero_ne_top)

end
end Collatz.Weights
