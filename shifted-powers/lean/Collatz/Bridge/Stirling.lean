module

public import Collatz.Bridge.Entropy

/-!
# Stirling's formula at bounded displacement

Both the time and the count may vary along an arbitrary filter.
The limit depends only on the bias.
-/

@[expose] public section

namespace Collatz.Bridge

open Filter Rates Real Stirling
open scoped Topology

noncomputable section

def density (q : ℝ) := (√(2*π*varBit q))⁻¹

lemma density_pos {q : ℝ} (hq : Bias q) : 0 < density q := by
  unfold density
  have hv := varBit_pos hq
  positivity

variable {I : Type*} {F : Filter I} {n k l : I → ℕ} {q A : ℝ}

lemma near_center (hn : Tendsto n F atTop)
    (ha : ∀ᶠ i in F, |(k i:ℝ)-n i*q| ≤ A) :
    Tendsto (fun i => (k i:ℝ)/n i) F (𝓝 q) := by
  have h := ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hn).const_div_atTop A
  have hl : Tendsto (fun i => q-A/n i) F (𝓝 q) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := q)).sub h
  have hu : Tendsto (fun i => q+A/n i) F (𝓝 q) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := q)).add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [ha,hn.eventually (eventually_gt_atTop 0)] with i hi hp
    have h₀ : 0 < (n i:ℝ) := by positivity
    rw [le_div_iff₀ h₀,sub_mul,div_mul_cancel₀ _ h₀.ne']
    linarith [(abs_le.mp hi).1]
  · filter_upwards [ha,hn.eventually (eventually_gt_atTop 0)] with i hi hp
    have h₀ : 0 < (n i:ℝ) := by positivity
    rw [div_le_iff₀ h₀,add_mul,div_mul_cancel₀ _ h₀.ne']
    linarith [(abs_le.mp hi).2]

lemma index_grows (hq : 0 < q) (hn : Tendsto n F atTop)
    (ha : ∀ᶠ i in F, |(k i:ℝ)-n i*q| ≤ A) :
    Tendsto k F atTop := by
  have h := (tendsto_natCast_atTop_iff (R := ℝ)).mpr hn
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono' F ?_ ((h.atTop_mul_const hq).atTop_add
    (tendsto_const_nhds (x := -A)))
  filter_upwards [ha] with i hi
  linarith [(abs_le.mp hi).1]

lemma tilt_limit (hq : Bias q) (hn : Tendsto n F atTop) (hk : Tendsto k F atTop)
    (hl : Tendsto l F atTop) (h : ∀ᶠ i in F, k i+l i=n i)
    (ha : ∀ᶠ i in F, |(k i:ℝ)-n i*q| ≤ A) :
    Tendsto (fun i => tilt q (n i) (k i) (l i)) F (𝓝 1) := by
  have ho := ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hn).const_div_atTop (-A^2/varBit q)
  have h₀ := (Real.continuous_exp.tendsto 0).comp ho
  rw [Real.exp_zero] at h₀
  have he : ∀ᶠ i in F, exp ((-A^2/varBit q)/n i) ≤ tilt q (n i) (k i) (l i) ∧
      tilt q (n i) (k i) (l i) ≤ 1 := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0),
      h,ha] with i h₁ h₂ h₃ h₄
    exact tilt_bound hq h₃ h₁ h₂ h₄
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds
    (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2)

lemma density_eq (hq : Bias q) :
    √π / (√π * √π) * √((1+0) / (2*q*(1-q))) * 1 = density q := by
  have hv := varBit_pos hq
  rw [mul_one,add_zero,one_div,Real.sqrt_inv,
    show 2*q*(1-q) = 2*varBit q by rw [varBit,mul_assoc],density,
    show 2*π*varBit q = π*(2*varBit q) by ring,Real.sqrt_mul pi_pos.le]
  field_simp

theorem atom_limit (hq : Bias q) (hn : Tendsto n F atTop)
    (h : ∀ᶠ i in F, k i+l i=n i)
    (ha : ∀ᶠ i in F, |(k i:ℝ)-n i*q| ≤ A) :
    Tendsto (fun i => rt (n i) * Rates.atom q (n i) (k i)) F (𝓝 (density q)) := by
  have hb : ∀ᶠ i in F, |(l i:ℝ)-n i*(1-q)| ≤ A := by
    filter_upwards [ha,h] with i hi he
    have hs : (k i:ℝ)+l i=n i := by exact_mod_cast he
    rw [show (l i:ℝ)-n i*(1-q) = -((k i:ℝ)-n i*q) by linarith,abs_neg]
    exact hi
  have hk := index_grows hq.1 hn ha
  have hl := index_grows hq.compl.1 hn hb
  have hs := tendsto_stirlingSeq_sqrt_pi
  have h₁ := (hs.comp hn).div ((hs.comp hk).mul (hs.comp hl)) (by positivity)
  have ht := ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hn).const_div_atTop 1
  have h₂ := (((tendsto_const_nhds (x := 1)).add ht).div
    (((tendsto_const_nhds (x := (2:ℝ))).mul (near_center hn ha)).mul (near_center hn hb))
    (by have := hq.1; have := hq.compl.1; positivity)).sqrt
  have hv := (h₁.mul h₂).mul (tilt_limit hq hn hk hl h ha)
  rw [density_eq hq] at hv
  apply hv.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0),
    h] with i h₃ h₄ hi
  exact (scaled_atom q hi h₃ h₄).symm

end

end Collatz.Bridge
