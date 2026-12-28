module

public import Weights.Slack
public import Weights.Slow

/-! The lower endpoint of the gain spectrum. Even the larger set where
the lower limit attains the least possible rate has dimension zero. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset Squares.Distances
open scoped Classical

noncomputable section

variable {x n b k m j s d t i a : ℕ}

open Slow Real Filter MeasureTheory Measure Rates
open scoped ENNReal NNReal Topology

variable {z : Ω} {u w c δ : ℝ}

lemma charge_loss (hs : 0 < u) (hw : 0 < w) (hu : w < 1)
    (hg : 4*δ*(-log w) ≤ (u/2)*log 2*log 2)
    (hz : z ∈ remains 0) (hn : 0 < n) (ht : dur n x = stamp z n)
    (hc : X z n ≤ (minimalRate+δ)*n) :
    price u ^ (dur n x+1) ≤ cost (price (u/2)) w n x := by
  apply (pow_le_pow_of_le_one (price_pos _).le (price_lt hs).le (Nat.le_succ _)).trans
  have hl := log2pos
  have ha : (slack n x:ℝ) * log 2 ≤ 4*δ*n := by
    rw [slack,Nat.cast_sub (by rw [ht]; exact (all_times hz hn).le),ht]
    push_cast
    rw [X,minimalRate] at hc
    linarith only [hc]
  have hb : (n:ℝ) ≤ dur n x := by rw [ht]; exact_mod_cast (stamp_range hz le_rfl hn).1
  have he : (slack n x:ℝ) * (-log w) ≤ u/2*log 2*dur n x := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [mul_le_mul_of_nonneg_left ha (neg_nonneg.mpr (log_neg hw hu).le),
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ u/2*log 2*log 2 by positivity)]
  rw [cost,price_pow,price_pow,← exp_log hw,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [he]

theorem loss_cover (hs : 0 < u) (hw : 0 < w) (hu : w < 1)
    (hg : 4*δ*(-log w) ≤ (u/2)*log 2*log 2)
    (hc : Summable (fun n => ∑ x ∈ labels n, cost (price (u/2)) w n x)) :
    hausdorffMeasure u (largeLoss (-(minimalRate+δ))) = 0 := by
  let v := cost (price (u/2)) w
  let S := fun n => (labels n).filter fun x => price u ^ (dur n x+1) ≤ v n x
  apply null_patches (α := fun _ => ℕ) (fun r => r^u) _ hc S
    (fun n x => dur n x+1) (fun n x => bits x (dur n x+1))
  · filter_upwards [eventually_gt_atTop 0] with n hn i hi
    exact Nat.le_succ_of_le (selected_dur (c := 0) hn (by rw [selected_zero]; exact
      (mem_filter.mp hi).1)).1
  · filter_upwards with n
    simp only [power_cost hs.le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => price_nn _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (sum_le_sum fun _ hx => (mem_filter.mp hx).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
      cost_nn (price_pos _).le hw.le _ _)
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩ m
  obtain ⟨n,hn,ht⟩ := frequently_atTop.mp h (m+1)
  rw [neg_mul,neg_neg] at ht
  obtain ⟨x,hx,hd,hh⟩ := hit_label (by omega : 0 < n) le_rfl
    (stamp_hit hz le_rfl (by omega))
  rw [selected_zero] at hx
  refine ⟨n,by omega,x,mem_filter.mpr ⟨hx,charge_loss hs hw hu hg hz (by omega) hd ht⟩,z,?_,rfl⟩
  rwa [hd]

theorem near_minimum (hs : 0 < u) :
    ∃ δ : ℝ, 0 < δ ∧ minimalRate+δ < 0 ∧
      hausdorffMeasure u (largeLoss (-(minimalRate+δ))) = 0 := by
  obtain ⟨w,hw,hu,hh⟩ := total_summable (price_pos (u/2)) (price_lt (by positivity))
  have hl := log2pos
  have hb := neg_pos.mpr (log_neg hw hu)
  have hp := neg_pos.mpr minimal_neg
  let d := min (-minimalRate/2) ((u/2)*log 2*log 2/(4*(-log w)))
  refine ⟨d,lt_min (by positivity) (by positivity),?_,loss_cover hs hw hu ?_ hh⟩
  · have he : d ≤ -minimalRate/2 := min_le_left _ _
    linarith
  have he : d ≤ (u/2)*log 2*log 2/(4*(-log w)) := min_le_right _ _
  linarith only [(le_div_iff₀ (by positivity)).mp he]

def slowest := address '' {z | z ∈ remains 0 ∧
  liminf (fun n : ℕ => X z n / n) atTop = minimalRate}

lemma slowest_sub (hd : 0 < δ) : slowest ⊆ largeLoss (-(minimalRate+δ)) := by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  have hu : ∀ᶠ n : ℕ in atTop, X z n / n ≤ Weights.rate 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr (rate_le_maximal hz hn)
  have hf := frequently_lt_of_liminf_lt
    (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (h.trans_lt (lt_add_of_pos_right _ hd))
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  apply (hf.and_eventually (eventually_gt_atTop 0)).mono
  intro n hn
  rw [neg_mul, neg_neg]
  exact ((div_lt_iff₀ (by exact_mod_cast hn.2 : (0:ℝ)<n)).mp hn.1).le

theorem slowest_null (hs : 0 < u) :
    hausdorffMeasure u slowest = 0 := by
  obtain ⟨δ,hd,_,hh⟩ := near_minimum hs
  exact measure_mono_null (slowest_sub hd) hh

theorem slowest_dimension : dimH slowest = 0 := by
  refine le_zero_iff.mp (dimH_le fun d hd => ?_)
  by_cases h : d = 0
  · simp [h]
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast pos_of_ne_zero h
  exact False.elim (ENNReal.zero_ne_top ((slowest_null h₀).symm.trans hd))

lemma min_subset (hc : 0 ≤ c) : rateLevel minimalRate c ⊆ slowest := by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  exact ⟨z,⟨remains_zero hz hc,h.liminf_eq⟩,rfl⟩

theorem min_dimension (hc : 0 ≤ c) : dimH (rateLevel minimalRate c) = 0 :=
  le_zero_iff.mp ((dimH_mono (min_subset hc)).trans_eq slowest_dimension)

end
end Clock
end Collatz.Weights
