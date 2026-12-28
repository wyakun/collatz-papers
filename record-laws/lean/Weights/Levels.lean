module

public import Histories.Ones
public import Weights.Spectrum

/-! Include both endpoints of the range of nonnegative gains.
The constant sequence of ones attains the maximum with margin one third. -/

@[expose] public section

namespace Collatz.Weights

open B2 Histories Rates MeasureTheory ProbabilityTheory
open Finset Filter Real
open scoped Topology ENNReal NNReal Classical

noncomputable section

variable {q s c : ℝ} {z : Ω} {n : ℕ}

open Function

lemma ones_run_bits {x u i : ℕ} (h : x+1=2^(n+1)*u) (hi : i ≤ n) :
    T^[i] x % 2 = 1 := by
  induction i generalizing x u n with
  | zero =>
    rw [iterate_zero_apply]
    exact (ones_data h).1
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ho := double_T_odd (ones_data h).1
      rw [iterate_succ_apply]
      apply ih (n := n) (u := 3*u) _ (by omega)
      rw [mul_left_comm]
      rw [pow_succ',mul_assoc] at h
      omega

lemma ones_run_margin (hn : 0 < n) :
    Histories.margin n (onesStart n) = 1/3 ∧ dur n (onesStart n) = n := by
  have h := (ones_eq n).trans (Nat.mul_one _).symm
  have hw := ones_win hn
  have hg := (ones_data h).2.1
  constructor
  · apply le_antisymm (margin_bounds hw).2
    have hu := table_bound (odd_iter hw.1 n) (n-1)
    rw [Histories.margin,ite_eq_left hw,jump,hg,← hw.2.1,ones_bias h]
    rw [le_div_iff₀ (by positivity)]
    rw [← Nat.sub_add_cancel hn] at *
    simp only [Nat.add_sub_cancel, pow_succ] at *
    linarith only [hu]
  rw [Histories.gain,div_pow] at hg
  apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
  field_simp at hg
  linarith

lemma all_true_hit (hn : 0 < n) : (fun _ => true) ∈ hit n (1/3) n := by
  obtain ⟨hm,hd⟩ := ones_run_margin hn
  have hx : onesStart n ∈ selected n (1/3) := mem_selected.mpr ⟨ones_label hn,hm.ge⟩
  nth_rw 2 [← hd]
  apply label_hit hn (by norm_num) hx
  rw [hd]
  ext i
  have h := (ones_eq n).trans (Nat.mul_one _).symm
  change true = decide (T^[i.val] (onesStart n)%2=1)
  simp only [ones_run_bits h (Nat.le_of_lt_succ i.isLt),decide_true]

theorem maximal_gain :
    address (fun _ => true) ∈ rateLevel (rate 1) (1/3) := by
  have hz : (fun _ => true) ∈ remains (1/3) :=
    Set.mem_iInter.mpr fun n => ⟨n+1,all_true_hit (Nat.succ_pos n)⟩
  refine ⟨_,⟨hz,?_⟩,rfl⟩
  apply (tendsto_const_nhds (x := rate 1)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := hit_unique hn (stamp_hit hz (by norm_num) hn) (all_true_hit hn)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rate,div_one,X,h]
  field_simp

theorem level_law (hl : Rates.slope ≤ q) (hu : q ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ (rateLevel (rate q) c).Nonempty ∧
      dimH (rateLevel (rate q) c) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateLevel (rate q) 0) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateUpper (rate q)) = ENNReal.ofReal (binaryEntropy q) := by
  rcases hu.eq_or_lt with rfl|h
  · have hz : ENNReal.ofReal (binaryEntropy 1) = 0 := by simp [binaryEntropy]
    have hc : 0 < (1:ℝ)/3 := by norm_num
    exact ⟨1/3,hc,⟨_,maximal_gain⟩,rate_bounds hc (by rw [hz]; exact zero_le)
      (by rw [hz,maximal_dim])⟩
  have hq : Bias q := ⟨slope_bias.1.trans_le hl,h⟩
  have he : ∃ u : ℝ, 0 < u ∧
      dimH (rateLevel (rate q) u) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateLevel (rate q) 0) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateUpper (rate q)) = ENNReal.ofReal (binaryEntropy q) := by
    rcases hl.eq_or_lt with rfl|hs
    · rw [rate_slope,entropy_slope]; exact spectrum_start
    exact positive_spectrum hq hs
  obtain ⟨u,hp,he⟩ := he
  refine ⟨u,hp,?_,he⟩
  by_contra! hh
  have hx := he.1
  rw [hh,dimH_empty] at hx
  exact (ENNReal.ofReal_pos.mpr (entropy_pos hq)).ne hx

lemma gain_subset_upper (a : ℝ) : largeGain a ⊆ rateUpper a := by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  refine ⟨z,⟨hz,le_limsup_of_frequently_le ?_ ?_⟩,rfl⟩
  · apply (h.and_eventually (eventually_gt_atTop 0)).mono
    rintro n ⟨hn,hp⟩
    exact (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mpr hn
  apply isBoundedUnder_of_eventually_le (a := log 3)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),X,mul_comm (log 3)]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) log2pos.le)

lemma higher_level {a b : ℝ} (hb : a < b) : rateLevel b 0 ⊆ largeGain a := by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  apply Eventually.frequently
  filter_upwards [h.eventually_const_lt hb, eventually_gt_atTop 0] with n hn hp
  exact ((lt_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mp hn).le

theorem gain_law (hl : Rates.slope ≤ q) (hu : q ≤ 1) :
    dimH (largeGain (rate q)) = ENNReal.ofReal (binaryEntropy q) := by
  obtain ⟨_,_,_,_,_,he⟩ := level_law hl hu
  apply le_antisymm ((dimH_mono (gain_subset_upper _)).trans he.le)
  rcases hu.eq_or_lt with rfl|h
  · simp [binaryEntropy]
  have ht : Tendsto (fun r => ENNReal.ofReal (binaryEntropy r)) (𝓝[>] q)
      (𝓝 (ENNReal.ofReal (binaryEntropy q))) :=
    (ENNReal.continuous_ofReal.comp entropy_continuous).continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr hb
  have hi : q < r := hr
  have hq := slope_bias.1.trans_le hl
  have hh : rate q < rate r := sub_lt_sub_left
    (div_lt_div_of_pos_left log2pos hq hi) _
  obtain ⟨_,_,_,_,hd,_⟩ := level_law (hl.trans hi.le) (le_of_lt hb)
  rw [← hd]
  exact dimH_mono (higher_level hh)

lemma rate_le_maximal (hz : z ∈ remains 0) (hn : 0 < n) :
    X z n ≤ rate 1 * n := by
  have hu : (n:ℝ) ≤ stamp z n := by exact_mod_cast (stamp_range hz le_rfl hn).1
  rw [X,rate,div_one]
  linarith only [mul_le_mul_of_nonneg_right hu log2pos.le]

lemma gain_empty {a : ℝ} (ha : rate 1 < a) : largeGain a = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  obtain ⟨n,hn,hb⟩ := frequently_atTop.mp h 1
  exact (mul_lt_mul_of_pos_right ha (by exact_mod_cast hn : (0:ℝ) < n)).not_ge
    (hb.trans (rate_le_maximal hz hn))

end
end Collatz.Weights
