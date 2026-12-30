module

public import Energy.Entropy.Charge
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! The entropy threshold and its relative entropy with respect to the tilted gaps. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

variable {θ : ℝ}

def gapEntropy (θ : ℝ) := -log θ - (1-θ)/θ * log (1-θ)

def Critical (θ : ℝ) := θ ∈ Set.Ioo (1/2:ℝ) (3/4) ∧ gapEntropy θ = log 3

lemma divergence_pos (h : θ ∈ Set.Ioo (0:ℝ) (3/4)) : 0 < divergence θ := by
  have ht := h.1
  have hq : 0 < 1-θ := by linarith [h.2]
  have h1 := log_lt_sub_one_of_pos (x := (4*θ/3)⁻¹) (by positivity)
    (inv_ne_one.mpr (by linarith [h.2]))
  have h2 := log_le_sub_one_of_pos (x := (4*(1-θ))⁻¹) (by positivity)
  rw [log_inv] at h1 h2
  have he : (4*θ/3)⁻¹-1+(1-θ)/θ*((4*(1-θ))⁻¹-1) = 0 := by field_simp;ring
  rw [divergence]
  linarith only [h1,he,mul_le_mul_of_nonneg_left h2 (div_pos hq ht).le]

lemma divergence_continuous (h : θ ∈ Set.Ioo (0:ℝ) 1) : ContinuousAt divergence θ := by
  have ht := h.1
  have hq := sub_pos.mpr h.2
  unfold divergence
  fun_prop (disch := positivity)

lemma entropy_deriv (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt gapEntropy (log (1-θ)/θ^2) θ := by
  have ht := h.1
  have hq := sub_pos.mpr h.2
  have hh := hasDerivAt_id θ
  have hd := hh.const_sub 1
  have he := (hh.log ht.ne').neg.sub ((hd.div hh ht.ne').mul (hd.log hq.ne'))
  simp only [id] at he
  convert he using 1
  · rfl
  simp only [Pi.div_apply,id]
  field_simp
  ring

lemma entropy_lo : log 3 < gapEntropy (1/2) := by
  have hh := log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
  rw [log_pow] at hh
  rw [gapEntropy,show (1:ℝ)-1/2 = 1/2 by norm_num,div_self (by norm_num : (1:ℝ)/2 ≠ 0),
    one_div,log_inv]
  push_cast at hh
  linarith

lemma entropy_hi : gapEntropy (3/4) < log 3 := by
  have hh := log_lt_log (by norm_num : (0:ℝ) < 4^4) (by norm_num : (4:ℝ)^4 < 3^6)
  rw [log_pow,log_pow] at hh
  rw [gapEntropy,show (1:ℝ)-3/4=1/4 by norm_num,show (1:ℝ)/4/(3/4)=1/3 by norm_num,
    log_div (by norm_num) (by norm_num),one_div 4,log_inv]
  push_cast at hh
  linarith

theorem critical_unique : ∃! θ : ℝ, Critical θ := by
  have sub : Set.Icc (1/2:ℝ) (3/4) ⊆ Set.Ioo 0 1 :=
    fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩
  have hc : ContinuousOn gapEntropy (Set.Icc (1/2:ℝ) (3/4)) :=
    fun _ h => (entropy_deriv (sub h)).continuousAt.continuousWithinAt
  have hm : StrictAntiOn gapEntropy (Set.Icc (1/2:ℝ) (3/4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro t ht
    have hv := sub (interior_subset ht)
    rw [(entropy_deriv hv).deriv]
    exact div_neg_of_neg_of_pos (log_neg (sub_pos.mpr hv.2) (sub_lt_self _ hv.1))
      (pow_pos hv.1 _)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/2 ≤ 3/4) hc
    (show log 3 ∈ Set.Icc _ _ from ⟨entropy_hi.le,entropy_lo.le⟩)
  refine ⟨t,⟨⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩,?_⟩
  · rintro rfl;exact entropy_lo.ne he.symm
  · rintro rfl;exact entropy_hi.ne he
  intro v hv
  exact hm.injOn ⟨hv.1.1.le,hv.1.2.le⟩ ht (hv.2.trans he.symm)

lemma critical_range (h : Critical θ) : θ ∈ Set.Ioo (0:ℝ) (3/4) :=
  ⟨lt_trans (by norm_num) h.1.1,h.1.2⟩

lemma critical_value (h : Critical θ) :
    divergence θ = log 4 / θ - 2*log 3 := by
  have ht := (critical_range h).1
  have hq : 0 < 1-θ := by linarith [h.1.2]
  have hh := h.2
  rw [divergence,log_div (by positivity) (by norm_num),log_mul (by norm_num) ht.ne',
    log_mul (by norm_num) hq.ne']
  unfold gapEntropy at hh
  have he : (1-θ)/θ * log 4 = log 4 / θ - log 4 := by field_simp
  rw [mul_add,he]
  linarith

theorem balanced (h : Critical θ) :
    ∃ s : ℝ, 1/2 < s ∧ s < 1 ∧ log (Overlap.rate s) = -s*divergence θ := by
  let s := -log (1-θ) / log 4
  have ht := (critical_range h).1
  have hq : 0 < 1-θ := by linarith [h.1.2]
  have hp : 0 < log 4 := log_pos (by norm_num)
  have hs1 : 1/2 < s := by
    have he := log_lt_log hq (show 1-θ < 1/2 by linarith [h.1.1])
    rw [one_div,log_inv] at he
    have he' : log 4 = 2*log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
    change 1/2 < -log (1-θ)/log 4
    rw [lt_div_iff₀ hp]
    linarith
  have hs2 : s < 1 := by
    have he := log_lt_log (by norm_num : (0:ℝ)<1/4)
      (show 1/4 < 1-θ by linarith [h.1.2])
    rw [one_div,log_inv] at he
    change -log (1-θ)/log 4 < 1
    rw [div_lt_iff₀ hp]
    linarith
  have hs : 0 < s := lt_trans (by norm_num) hs1
  have he : s * log 4 = -log (1-θ) := div_mul_cancel₀ _ hp.ne'
  have hk : (4:ℝ)^s - 1 = θ/(1-θ) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 4),mul_comm,he,Real.exp_neg,exp_log hq]
    field_simp
    ring
  refine ⟨s,hs1,hs2,?_⟩
  rw [critical_value h,Overlap.rate_formula hs,hk,log_div (by positivity) (by positivity),
    log_rpow (by norm_num : (0:ℝ) < 3),log_div ht.ne' hq.ne']
  have hh := h.2
  unfold gapEntropy at hh
  have ha : s*(log 4/θ) = (1-θ)/θ*(-log (1-θ))-log (1-θ) := by
    rw [← mul_div_assoc,he]
    field_simp
    ring
  rw [neg_mul,mul_sub,ha]
  linarith

end
end Energy.Entropy
