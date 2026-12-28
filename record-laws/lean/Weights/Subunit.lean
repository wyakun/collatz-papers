module

public import Weights.Negative
public import Weights.Null
public import Weights.Support
public import Weights.Birth

/-! An interval below one with summable powers and a nontrivial dimension bound, independent of all three inputs. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories B2 MeasureTheory
open scoped ENNReal NNReal

lemma half_price : price 1 = 1/2 := by rw [price_eq, rpow_neg_one]; ring

lemma fair_exp : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ n : ℕ, 0 < n → Z 1 0 n ≤ C*exp (-a*n) := by
  have he : biasOf 1 = 1/2 := by rw [biasOf,half_price]; ring
  have hb : biasOf 1 < Rates.slope := by linarith [slope_bounds.1]
  obtain ⟨a,C,ha,hC,H⟩ := negative_survival (chosen_bias zero_lt_one) hb
  refine ⟨a,C,ha,hC,?_⟩
  intro n hn
  have hv := H n hn 0 le_rfl
  rw [survive_Z _ hn le_rfl, normAt, Real.rpow_one,show (2:ℝ)-1=1 by norm_num,
    one_pow,one_mul] at hv
  exact hv

lemma weighted_fair {s δ : ℝ} (hd : 0 ≤ δ) (hs : 1-δ ≤ s) {n : ℕ} (hn : 0 < n) :
    Z s 0 n ≤ exp (3*δ*log 2*n)*Z 1 0 n := by
  unfold Z
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [price_pow,price_pow,← exp_add]
  apply exp_le_exp.mpr
  have hu : (dur n x:ℝ) ≤ 3*n := by exact_mod_cast (selected_dur hn hx).2.le
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ log 2*dur n x),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ δ*log 2)]

theorem exponential_range : ∃ s₀ d C : ℝ, theta < s₀ ∧ s₀ < 1 ∧ 0 < d ∧ 0 < C ∧
    ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, 0 < n → Z s 0 n ≤ C*exp (n*(-d)) := by
  obtain ⟨a,C,ha,hC,H⟩ := fair_exp
  let δ := min ((1-theta)/2) (a/(6*log 2))
  have ht := theta_lt_one
  have hl := log2pos
  have hd : 0 < δ := lt_min (by linarith) (by positivity)
  have hu : δ ≤ (1-theta)/2 := min_le_left _ _
  have hv : δ ≤ a/(6*log 2) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hv
  refine ⟨1-δ,a/2,C,by linarith,by linarith,by positivity,hC,?_⟩
  intro s hs n hn
  apply (weighted_fair hd.le hs hn).trans
  apply (mul_le_mul_of_nonneg_left (H n hn) (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

lemma inverse_of_Z {s : ℝ} (hs : 0 < s) (hZ : Summable (Z s 0)) :
    Summable (invLabel s) ∧ Summable (topLabel s) := by
  have hn (n : ℕ) : 0 ≤ inverse s n :=
    sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : Summable (inverse s) := by
    apply Summable.of_norm_bounded_eventually_nat (hZ.mul_left (liftFactor s))
    filter_upwards [eventually_gt_atTop 1] with n hh
    rw [Real.norm_of_nonneg (hn n)]
    cases n with
    | zero => omega
    | succ n => exact inverse_upper (by omega) hs
  have hi : Summable (invLabel s) := by
    apply summable_of_sum_le (c := ∑' i, inverse s i) (inv_nn _)
    intro u
    rw [← sum_filter_of_ne (p := occurs)]
    · apply (entry_sum_le _ _ fun _ h => (mem_filter.mp h).2).trans
      exact ht.sum_le_tsum _ (fun i _ => hn i)
    intro x _ hx
    by_contra ho
    exact hx (ite_eq_right ho)
  exact ⟨hi,Summable.of_nonneg_of_le (top_nn _) (top_le hs) hi⟩

theorem subunit : ∃ s₀ : ℝ, theta < s₀ ∧ s₀ < 1 ∧
    ∀ s : ℝ, s₀ ≤ s → Summable (Z s 0) ∧ Summable (invLabel s) ∧
      Summable (topLabel s) ∧ Measure.hausdorffMeasure s tree = 0 := by
  obtain ⟨s₀,d,C,ht,h₀,hd,_,H⟩ := exponential_range
  refine ⟨s₀,ht,h₀,?_⟩
  intro s hs
  have hZ : Summable (Z s 0) := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd)).mul_left C)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (show 0 ≤ Z s 0 n from sum_nonneg fun _ _ => price_nn _ _)]
    exact H _ hs n hn
  have hp := (theta_pos.trans ht).trans_le hs
  obtain ⟨ha,hb⟩ := inverse_of_Z hp hZ
  exact ⟨hZ,ha,hb,null_of_Z hp hZ⟩

theorem dimension_strict : dimH tree < 1 := by
  obtain ⟨s,ht,hu,h⟩ := subunit
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_one.mpr hu)
  have hs := theta_pos.trans ht
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hs.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (s := tree) (d := ⟨s,hs.le⟩)
    ((h s le_rfl).2.2.2.trans_ne ENNReal.zero_ne_top)

theorem unrestricted_variation : ∃ s₀ : ℝ, theta < s₀ ∧ s₀ < 1 ∧
    ∀ s : ℝ, s₀ ≤ s →
      Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) ∧
      Summable (fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s|) ∧
      Summable (fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-s)) ∧
      Tendsto (fun n => ∑' x, weightedChange s n x) atTop (𝓝 0) := by
  obtain ⟨s₀,ht,hu,h⟩ := subunit
  refine ⟨s₀,ht,hu,?_⟩
  intro s hs
  obtain ⟨_,hi,hb,_⟩ := h s hs
  have hp := (theta_pos.trans ht).trans_le hs
  exact ⟨mass_convergence_of_sum hb hp,variation_of_sum hb hp,
    set_variation_of_sum hi,support_of_sum hi⟩

end
end Collatz.Weights
