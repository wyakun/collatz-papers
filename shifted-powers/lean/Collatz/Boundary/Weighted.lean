module

public import Collatz.Boundary.Abel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

/-- Cesàro convergence with the clock starting at one. -/
def HasMean (f : ℕ → ℂ) (c : ℂ) :=
  Tendsto (fun N : ℕ => (∑ i ∈ range N, f (i+1)) / (N:ℂ)) atTop (𝓝 c)

variable {f : ℕ → ℂ} {c : ℂ} {C ε : ℝ}

lemma parts_majorant (n : ℕ) (w : ℕ → ℝ) (hw : Antitone w) (hp : ∀ i, 0 ≤ w i)
    (g : ℕ → ℂ) (b : ℕ → ℝ)
    (h : ∀ k, ‖∑ i ∈ range k, g i‖ ≤ ∑ i ∈ range k, b i) :
    ‖∑ i ∈ range n, w i • g i‖ ≤ ∑ i ∈ range n, w i * b i := by
  rw [sum_range_by_parts]
  have hb := sum_range_by_parts w b n
  simp only [smul_eq_mul] at hb
  rw [hb,sub_eq_add_neg (w _ * _),← sum_neg_distrib]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_smul,norm_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_left (h n) (hp _)
  · apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ i))),← neg_mul]
    exact mul_le_mul_of_nonneg_left (h _) (by linarith [hw (Nat.le_succ i)])

lemma weighted_bound (w : ℕ → ℝ) (hw : Antitone w) (hp : ∀ i, 0 ≤ w i)
    (hs : Summable w) (hf : Summable fun i => f (i+1) * (w i:ℂ))
    (he : ∀ n : ℕ, ‖residual f c n‖ ≤ C + ε * n) :
    ‖(∑' i, f (i+1) * (w i:ℂ)) - (↑(∑' i, w i) : ℂ) * c‖ ≤ C * w 0 + ε * ∑' i, w i := by
  have hn (n : ℕ) : ‖∑ i ∈ range n, f (i+1) - (n:ℂ)*c‖ ≤ C + ε*n := he n
  have ht := hf.hasSum.tendsto_sum_nat.sub
    (((Complex.continuous_ofReal.tendsto _).comp hs.hasSum.tendsto_sum_nat).mul_const c)
  refine le_of_tendsto_of_tendsto ht.norm
    (tendsto_const_nhds.add (hs.hasSum.tendsto_sum_nat.const_mul ε)) ?_
  let b (i : ℕ) := (if i = 0 then C else 0) + ε
  have hh (k : ℕ) : ‖∑ i ∈ range k, (f (i+1) - c)‖ ≤ ∑ i ∈ range k, b i := by
    by_cases hk : k = 0
    · simp [hk]
    simpa only [b,sum_add_distrib,sum_ite_eq',mem_range,Nat.pos_of_ne_zero hk,ite_true,
      sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,mul_comm ε] using hn k
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have h := parts_majorant n w hw hp (fun i => f (i+1)-c) b hh
  simp only [Function.comp_apply,Complex.ofReal_sum]
  simp only [b,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_range,hn',ite_true,
    ← sum_mul,Complex.real_smul,mul_sub,sum_sub_distrib] at h
  simpa only [mul_comm C,mul_comm ε,mul_comm (f _)] using h

theorem weighted_mean (hc : HasMean f c) (w : ℝ → ℕ → ℝ) {m : ℝ → ℝ} {L : ℝ}
    (hm : Tendsto m (𝓝[<] 1) (𝓝 0))
    (hl : Tendsto (fun r => m r * ∑' i, w r i) (𝓝[<] 1) (𝓝 L))
    (ha : ∀ r ∈ Set.Ioo (0:ℝ) 1, 0 ≤ m r ∧ w r 0 ≤ 1 ∧ Antitone (w r) ∧
      (∀ i, 0 ≤ w r i) ∧ Summable (w r) ∧
      Summable (fun i => f (i+1) * (w r i:ℂ))) :
    Tendsto (fun r => (m r:ℂ) * ∑' i, f (i+1) * (w r i:ℂ)) (𝓝[<] 1) (𝓝 ((L:ℂ)*c)) := by
  have hv := ((Complex.continuous_ofReal.tendsto _).comp hl).mul_const c
  simp only [Function.comp_def,Complex.ofReal_mul,mul_assoc] at hv
  suffices hh : Tendsto (fun r => (m r:ℂ) * (∑' i, f (i+1) * (w r i:ℂ)) -
      (m r:ℂ) * ((↑(∑' i, w r i):ℂ)*c)) (𝓝[<] 1) (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using hh.add hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (|L|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC⟩ := sublinear hc hd
  have ht : 0 ≤ C := by simpa [residual] using hC 0
  have he : 0*C + δ*L < ε := by
    have e : δ * (|L|+1) = ε := div_mul_cancel₀ _ (by positivity)
    rw [zero_mul,zero_add]
    exact (mul_lt_mul_of_pos_left ((le_abs_self L).trans_lt (lt_add_one _)) hd).trans_eq e
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num),
    ((hm.mul_const C).add (hl.const_mul δ)).eventually (gt_mem_nhds he)] with r hr hb
  obtain ⟨hp,h0,hw,hn,hs,hf⟩ := ha r hr
  rw [dist_zero_right,← mul_sub,norm_mul,Complex.norm_real,norm_of_nonneg hp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (weighted_bound _ hw hn hs hf hC) hp) ?_
  rw [mul_add,← mul_assoc _ C,mul_left_comm _ δ]
  exact lt_of_le_of_lt (add_le_add_left (mul_le_of_le_one_right (mul_nonneg hp ht) h0) _) hb

lemma series_weighted {w : ℕ → ℝ} (hf : ∃ B : ℝ, ∀ n, ‖f (n+1)‖ ≤ B)
    (hw : Summable w) : Summable fun i => f (i+1) * (w i:ℂ) := by
  obtain ⟨B,hB⟩ := hf
  refine Summable.of_norm_bounded (hw.norm.mul_left B) ?_
  intro i
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _)

def logWeight (r : ℝ) (n : ℕ) := r^(n+1)/((n:ℝ)+1)

lemma clock_zero : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1:ℝ))) (s := Set.Iio 1))
  · filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr hr

theorem log_abel (hc : HasMean f c) (hf : ∃ B : ℝ, ∀ n, ‖f (n+1)‖ ≤ B) :
    Tendsto (fun r : ℝ => (↑(-log (1-r))⁻¹:ℂ) *
      ∑' i, f (i+1) * (logWeight r i:ℂ)) (𝓝[<] 1) (𝓝 c) := by
  have ht := tendsto_inv_atTop_zero.comp
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp clock_zero))
  have h (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) : HasSum (logWeight r) (-log (1-r)) :=
    hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hr.1]; exact hr.2)
  have hs : Tendsto (fun r : ℝ => (-log (1-r))⁻¹ * ∑' i, logWeight r i)
      (𝓝[<] 1) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [(h _ hr).tsum_eq,inv_mul_cancel₀ (neg_pos.mpr (log_neg (by linarith [hr.2])
      (by linarith [hr.1]))).ne']
  have ha (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) := (h _ hr).summable
  simp only [Function.comp_def] at ht
  have he := weighted_mean hc logWeight ht hs (by
    intro r hr
    have hp := hr.1
    refine ⟨inv_nonneg.mpr (neg_pos.mpr (log_neg (by linarith [hr.2])
      (by linarith))).le,by simpa [logWeight] using hr.2.le,?_,fun n => by unfold logWeight; positivity,
      ha _ hr,series_weighted hf (ha _ hr)⟩
    intro n m hnm
    unfold logWeight
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hp.le hr.2.le
      (Nat.add_le_add_right hnm 1)) (by positivity) (by gcongr))
  simpa only [Complex.ofReal_one,one_mul,Complex.ofReal_inv] using he

end

end Collatz.Boundary
