module

public import Collatz.Boundary.Weighted
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Real

noncomputable section

open MeasureTheory Set

def rootWeight (r : ℝ) (n : ℕ) := r^(n+1)/√((n:ℝ)+1)

variable {r : ℝ}

lemma root_sum (hr : 0 < r) (hl : r < 1) : Summable (rootWeight r) := by
  have h : Summable fun i : ℕ => r^(i+1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.le hl)
  refine Summable.of_nonneg_of_le (fun _ => by unfold rootWeight; positivity) ?_ h
  intro n
  exact div_le_self (by positivity) (by simp)

lemma root_anti (hr : 0 < r) (hl : r < 1) : Antitone (rootWeight r) := by
  intro n m hnm
  unfold rootWeight
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hr.le hl.le
    (Nat.add_le_add_right hnm 1)) (by positivity) (by gcongr)

lemma root_comparison (hr : 0 < r) (hl : r < 1) :
    |(∑' n, rootWeight r n) - √π / √(-log r)| ≤ 2 := by
  let s := -log r
  have hs : 0 < s := neg_pos.mpr (log_neg hr hl)
  let g (x : ℝ) := x ^ ((1:ℝ)/2-1) * exp (-(s*x))
  have he : (∫ x in Ioi 0, g x) = √π / √s := by
    rw [show g = _ from rfl,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hs,
      Real.Gamma_one_half_eq,← sqrt_eq_rpow,one_div,sqrt_inv,mul_comm,div_eq_mul_inv]
  have hi : IntegrableOn g (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at he
    exact (show 0 < √π / √s by positivity).ne he
  have ge (x : ℝ) (hx : 0 ≤ x) : g x = exp (-(s*x)) / √x := by
    unfold g
    rw [show (1:ℝ)/2-1 = -(1/2) by norm_num,rpow_neg hx,← sqrt_eq_rpow,
      mul_comm,div_eq_mul_inv]
  have ha : AntitoneOn g (Ici (1:ℝ)) := by
    intro x hx y hy hxy
    have hx' := zero_lt_one.trans_le hx
    rw [ge x hx'.le,ge y (hx'.le.trans hxy)]
    gcongr
  have hp (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ g x := by
    rw [ge x (le_of_lt hx)]
    positivity
  have hw (n : ℕ) : g ↑(n+1) = rootWeight r n := by
    rw [ge _ (by positivity),rootWeight,show -(s*↑(n+1)) = (↑(n+1):ℝ)*log r by unfold s; ring,
      exp_nat_mul,exp_log hr,Nat.cast_add,Nat.cast_one]
  have ht : Summable fun n : ℕ => g n := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hw]
    exact root_sum hr hl
  have h1 : IntegrableOn g (Ioc 0 1) := hi.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn g (Ioi 1) := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsum := setIntegral_union (Ioc_disjoint_Ioi (le_refl (1:ℝ))) measurableSet_Ioi h1 h2
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one,he] at hsum
  have h3 : (∫ x in Ioc (0:ℝ) 1, x ^ ((1:ℝ)/2-1)) = 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hh : IntegrableOn (fun x : ℝ => x ^ ((1:ℝ)/2-1)) (Ioc 0 1) := by
    by_contra h
    rw [integral_undef h] at h3
    norm_num at h3
  have hu := (setIntegral_mono_on h1 hh measurableSet_Ioc (by
    intro x hx
    exact mul_le_of_le_one_right (rpow_nonneg hx.1.le _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hs.le hx.1.le))))).trans h3.le
  have hv : 0 ≤ ∫ x in Ioc (0:ℝ) 1, g x := setIntegral_nonneg measurableSet_Ioc (fun x hx => hp x hx.1)
  have hv' (x : ℝ) (hx : x ∈ Ioi ↑(1:ℕ)) : 0 ≤ g x := hp x (lt_trans (by norm_num) hx)
  have ha' : AntitoneOn g (Ici ↑(1:ℕ)) := by simpa using ha
  have ht' := ha'.integral_le_tsum_comp_add 1 ht hv'
  have hw' := ha'.tsum_comp_add_le_integral 1 (by simpa using h2) hv'
  simp only [hw,Nat.cast_one] at ht' hw'
  have hz := (root_sum hr hl).tsum_eq_zero_add
  simp only [rootWeight,Nat.cast_zero,zero_add,sqrt_one,pow_one,div_one] at hz
  change (∑' i, rootWeight r i) = r + ∑' i, rootWeight r (i+1) at hz
  change |(∑' i, rootWeight r i) - √π / √s| ≤ 2
  rw [abs_le]
  constructor <;> linarith

lemma log_ratio : Tendsto (fun r : ℝ => (1-r)/(-log r)) (𝓝[<] 1) (𝓝 1) := by
  have hb : ∀ᶠ r : ℝ in 𝓝[<] 1, r ≤ (1-r)/(-log r) ∧ (1-r)/(-log r) ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    have hp := neg_pos.mpr (log_neg hr.1 hr.2)
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hr.1)) hr.1.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ hr.1.ne',mul_one] at h
    exact ⟨(le_div_iff₀ hp).mpr h,(div_le_iff₀ hp).mpr (by linarith [log_le_sub_one_of_pos hr.1])⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

lemma root_zero : Tendsto (fun r : ℝ => √(1-r)) (𝓝[<] 1) (𝓝 0) := by
  have h := (continuous_sqrt.tendsto 0).comp (tendsto_nhdsWithin_iff.mp clock_zero).1
  rw [sqrt_zero] at h
  exact h

theorem root_weight_limit :
    Tendsto (fun r : ℝ => √(1-r) * ∑' i, rootWeight r i) (𝓝[<] 1) (𝓝 (√π)) := by
  have h : Tendsto (fun r : ℝ => √(1-r) * (√π/√(-log r))) (𝓝[<] 1) (𝓝 (√π)) := by
    have ht := ((continuous_sqrt.tendsto 1).comp log_ratio).mul_const (√π)
    rw [sqrt_one,one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp_apply,sqrt_div (sub_nonneg.mpr (le_of_lt hr))]
    ring
  apply h.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun r => dist_nonneg) ?_
    (show Tendsto (fun r : ℝ => √(1-r) * 2) _ _ from by simpa using root_zero.mul_const 2)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (root_comparison hr.1 hr.2) (sqrt_nonneg _)

theorem root_abel {f : ℕ → ℂ} {c : ℂ} (hc : HasMean f c)
    (hf : ∃ B : ℝ, ∀ n, ‖f (n+1)‖ ≤ B) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * ∑' i, f (i+1) * (rootWeight r i:ℂ))
      (𝓝[<] 1) (𝓝 ((√π:ℂ)*c)) := by
  apply weighted_mean hc _ root_zero root_weight_limit
  intro r hr
  have hp := hr.1
  exact ⟨sqrt_nonneg _,by simpa [rootWeight] using hr.2.le,root_anti hp hr.2,
    fun n => by unfold rootWeight; positivity,root_sum hp hr.2,series_weighted hf (root_sum hp hr.2)⟩

end

end Collatz.Boundary
