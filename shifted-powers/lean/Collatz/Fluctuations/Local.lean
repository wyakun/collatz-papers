module

public import Collatz.Fluctuations.Factor

/-!
# Binomial mass on a moving central scale
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

variable {q u : ℝ} {I : Type*} {F : Filter I} {n k l : I → ℕ}

lemma distance_compl (h : ∀ᶠ i in F, k i + l i = n i)
    (hd : Tendsto (fun i => distance q (n i) (k i)) F (𝓝 u)) :
    Tendsto (fun i => distance (1-q) (n i) (l i)) F (𝓝 (-u)) := by
  apply hd.neg.congr'
  filter_upwards [h] with i hi
  have hh : (k i:ℝ) + l i = n i := by exact_mod_cast hi
  simp only [distance,← neg_div]
  congr 1
  linarith

theorem tilt_gaussian (hq : Bias q) (hn : Tendsto n F atTop)
    (h : ∀ᶠ i in F, k i+l i=n i)
    (hd : Tendsto (fun i => distance q (n i) (k i)) F (𝓝 u)) :
    Tendsto (fun i => tilt q (n i) (k i) (l i))
      F (𝓝 (exp (-u^2/(2*varBit q)))) := by
  have he := distance_compl h hd
  have hk := index_limit hq.1 hn (center_limit hn hd)
  have hl := index_limit hq.compl.1 hn (center_limit hn he)
  have ht := (side_limit hq.1 hn hd).add (side_limit hq.compl.1 hn he)
  have h₁ := hq.1
  have h₂ := hq.compl.1
  rw [show u^2/q*(-1/2)+(-u)^2/(1-q)*(-1/2) = -u^2/(2*varBit q) by
    rw [varBit]; field_simp; ring] at ht
  refine ((Real.continuous_exp.tendsto _).comp ht).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0),h] with i h₃ h₄ h₅ hi
  simp only [Function.comp_apply]
  rw [← exp_log (tilt_pos hq hi h₃ h₄)]
  congr 1
  rw [tilt,log_mul (by positivity) (by positivity),log_pow,log_pow]
  have hh : (k i:ℝ) + l i = n i := by exact_mod_cast hi
  linarith

theorem atom_gaussian (hq : Bias q) (hn : Tendsto n F atTop)
    (h : ∀ᶠ i in F, k i+l i=n i)
    (hd : Tendsto (fun i => distance q (n i) (k i)) F (𝓝 u)) :
    Tendsto (fun i => rt (n i) * Rates.atom q (n i) (k i))
      F (𝓝 (density q * exp (-u^2/(2*varBit q)))) := by
  have ha := center_limit hn hd
  have hb := center_limit hn (distance_compl h hd)
  have hk := index_limit hq.1 hn ha
  have hl := index_limit hq.compl.1 hn hb
  have hs := tendsto_stirlingSeq_sqrt_pi
  have h₁ := (hs.comp hn).div ((hs.comp hk).mul (hs.comp hl)) (by positivity)
  have ht := ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hn).const_div_atTop 1
  have h₂ := (((tendsto_const_nhds (x := 1)).add ht).div
    (((tendsto_const_nhds (x := (2:ℝ))).mul ha).mul hb)
    (by have := hq.1; have := hq.compl.1; positivity)).sqrt
  have hv := (h₁.mul h₂).mul (tilt_gaussian hq hn h hd)
  rw [show √π/(√π*√π)*√((1+0)/(2*q*(1-q))) = density q by
    simpa only [mul_one] using density_eq hq] at hv
  apply hv.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0),
    h] with i h₃ h₄ hi
  exact (scaled_atom q hi h₃ h₄).symm

end

end Collatz.Fluctuations
