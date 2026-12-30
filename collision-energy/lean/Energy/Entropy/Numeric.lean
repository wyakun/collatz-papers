module

public import Energy.Entropy.Upper

@[expose] public section

/-! Rational logarithm bounds for the geometric example. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

set_option maxHeartbeats 800000 in
lemma example_cost :
    603949/100000 < 1 / divergence (110539/200000) ∧
      1 / divergence (110539/200000) < 603950/100000 := by
  have ha := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(-39461/260539:ℝ)| < 1) 6)
  have hb := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(39461/139461:ℝ)| < 1) 8)
  norm_num [Finset.sum_range_succ] at ha hb
  have hd := divergence_pos (θ := 110539/200000) (by constructor <;> norm_num)
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  norm_num [divergence]
  constructor <;> linarith only [ha,hb]

set_option maxHeartbeats 850000 in
lemma log23 :
    693147180559/10^12 < log 2 ∧ log 2 < 693147180561/10^12 ∧
    1098612288667/10^12 < log 3 ∧ log 3 < 1098612288669/10^12 := by
  have ha := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(1/3:ℝ)| < 1) 14)
  have hb := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(1/5:ℝ)| < 1) 10)
  norm_num [Finset.sum_range_succ] at ha hb
  rw [log_div (by norm_num) (by norm_num)] at hb
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb]

set_option maxHeartbeats 850000 in
lemma entropy_bracket :
    log 3 < gapEntropy (6090897679/10^10) ∧
    gapEntropy (6090897680/10^10) < log 3 := by
  have h2 (x : ℝ) (hx : 0 < x) : log x = log (2*x) - log 2 := by
    rw [log_mul (by norm_num) hx.ne']
    ring
  have h1 := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(1090897679/11090897679:ℝ)| < 1) 6)
  have h2' := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(-1090897679/8909102321:ℝ)| < 1) 6)
  have h3 := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(1090897680/11090897680:ℝ)| < 1) 6)
  have h4 := abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(-1090897680/8909102320:ℝ)| < 1) 6)
  norm_num [Finset.sum_range_succ] at h1 h2' h3 h4
  constructor
  · rw [gapEntropy,h2 (6090897679/10^10) (by norm_num),h2 (1-_) (by norm_num)]
    norm_num
    linarith only [h1,h2',log23]
  rw [gapEntropy,h2 (6090897680/10^10) (by norm_num),h2 (1-_) (by norm_num)]
  norm_num
  linarith only [h3,h4,log23]

theorem critical_bracket {t : ℝ} (h : Critical t) :
    t ∈ Set.Ioo (6090897679/10^10:ℝ) (6090897680/10^10) := by
  have sub : Set.Icc (6090897679/10^10:ℝ) (6090897680/10^10) ⊆ Set.Ioo (1/2) (3/4) :=
    fun _ hv => ⟨lt_of_lt_of_le (by norm_num) hv.1,lt_of_le_of_lt hv.2 (by norm_num)⟩
  have hc : ContinuousOn gapEntropy
      (Set.Icc (6090897679/10^10:ℝ) (6090897680/10^10)) := by
    intro v hv
    exact (entropy_deriv ⟨lt_trans (by norm_num) (sub hv).1,
      lt_trans (sub hv).2 (by norm_num)⟩).continuousAt.continuousWithinAt
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' (by norm_num) hc
    (show log 3 ∈ Set.Icc _ _ from ⟨entropy_bracket.2.le,entropy_bracket.1.le⟩)
  rw [critical_unique.unique h (show Critical v from ⟨sub hv,he⟩)]
  refine ⟨hv.1.lt_of_ne ?_,hv.2.lt_of_ne ?_⟩
  · rintro rfl
    exact entropy_bracket.1.ne he.symm
  rintro rfl
  exact entropy_bracket.2.ne he

theorem critical_cost {t : ℝ} (h : Critical t) :
    12692714/10^6 < 1 / divergence t ∧ 1 / divergence t < 12692715/10^6 := by
  have ht := critical_bracket h
  have hd := divergence_pos (critical_range h)
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd,critical_value h]
  have hp : 0 < log 4 := log_pos (by norm_num)
  have hl := div_lt_div_of_pos_left hp (by norm_num) ht.1
  have hu := div_lt_div_of_pos_left hp (critical_range h).1 ht.2
  have he : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  constructor <;> linarith only [hl,hu,he,log23]

end
end Energy.Entropy
