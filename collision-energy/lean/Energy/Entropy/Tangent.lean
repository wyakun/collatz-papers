module

public import Energy.Entropy.Charge

@[expose] public section

/-! The one-gap comparison cost has logarithmic derivative equal to
the relative entropy at zero. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

variable {θ : ℝ}

lemma factor_pos (hθ : θ ∈ Set.Ioo (0:ℝ) 1) {u : ℝ} (hw : waitFactor θ u < 1) :
    0 < factor θ u := by
  have ht := hθ.1
  exact div_pos (by unfold hitFactor; positivity) (sub_pos.mpr hw)

theorem tangent (hθ : θ ∈ Set.Ioo (0:ℝ) 1) {x : ℝ} (hx : 0 < x)
    (ht : divergence θ < log x) :
    ∃ u : ℝ, 0 < u ∧ waitFactor θ u < 1 ∧ factor θ u < x^u := by
  have h := hθ.1
  have hq := sub_pos.mpr hθ.2
  have h1 := HasDerivAt.const_rpow hx (hasDerivAt_id (0:ℝ))
  have h2 := (HasDerivAt.const_rpow (by positivity : 0 < 4*(1-θ))
    (hasDerivAt_id (0:ℝ))).const_mul (1-θ)
  have h3 := (HasDerivAt.const_rpow (by positivity : 0 < 4*θ/3)
    (hasDerivAt_id (0:ℝ))).const_mul θ
  have he := (h1.mul (h2.const_sub 1)).sub h3
  simp only [id,rpow_zero,mul_one,one_mul,sub_sub_cancel] at he
  have hp : 0 < log x*θ + -((1-θ)*log (4*(1-θ))) - θ*log (4*θ/3) := by
    unfold divergence at ht
    field_simp at ht
    linarith
  have hu := he.tendsto_slope_zero_right.eventually (eventually_gt_nhds hp)
  have h0 : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hpos,hest⟩ := (h0.and hu).exists
  change 0 < u⁻¹ • (x^(0+u)*(1-(1-θ)*(4*(1-θ))^(0+u))-θ*(4*θ/3)^(0+u) -
    (x^(0:ℝ)*(1-(1-θ)*(4*(1-θ))^(0:ℝ))-θ*(4*θ/3)^(0:ℝ))) at hest
  simp only [smul_eq_mul,zero_add,rpow_zero,one_mul,mul_one,sub_sub_cancel,
    sub_self,sub_zero] at hest
  have h4 : hitFactor θ u < x^u * (1-waitFactor θ u) :=
    sub_pos.mp (pos_of_mul_pos_right hest (inv_nonneg.mpr hpos.le))
  have h5 : 0 < 1-waitFactor θ u := pos_of_mul_pos_right
    ((show 0 < hitFactor θ u by unfold hitFactor; positivity).trans h4)
    (rpow_nonneg hx.le _)
  exact ⟨u,hpos,sub_pos.mp h5,(div_lt_iff₀ h5).mpr h4⟩

end
end Energy.Entropy
