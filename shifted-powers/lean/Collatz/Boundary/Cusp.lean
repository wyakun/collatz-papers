module

public import Collatz.Boundary.Square
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

open Powers Rates Collatz.Oscillation

variable {a : ℕ → ℝ} {z ξ c : ℂ} {r K : ℝ}


lemma radial_continuous (h : Converges a z) (hp : 0 < ‖z‖) :
    Tendsto (fun r : ℝ => gf a (r*z)) (𝓝[<] 1) (𝓝 (gf a z)) := by
  refine (h.continuous (x := z) (show ‖z‖ ≤ ‖z‖ from le_rfl)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨approaching z,?_⟩)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact (radial_in rfl hp hr).le

lemma radial_project (h : Converges a z) (hp : 0 < ‖z‖) (L : ℂ →L[ℝ] ℝ)
    (ht : Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a) (r*z)) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun r : ℝ => L (gf a z - gf a (r*z)) / √(1-r)) (𝓝[<] 1) (𝓝 (L (2*c*z))) := by
  have hs := Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)
  apply HasDerivAt.lhopital_zero_nhdsLT
    (f' := fun r : ℝ => L (-(deriv (gf a) (r*z) * z)))
    (g' := fun r : ℝ => -1 / (2*√(1-r)))
  · filter_upwards [hs] with r hr
    have hd := (h.analytic (radial_in rfl hp hr)).differentiableAt.hasDerivAt
    have hm := hd.comp (r:ℂ) ((hasDerivAt_id' (r:ℂ)).mul_const z)
    simp only [one_mul] at hm
    exact L.hasFDerivAt.comp_hasDerivAt _ (hm.comp_ofReal.const_sub _)
  · filter_upwards [hs] with r hr
    exact ((hasDerivAt_id' r).const_sub (1:ℝ)).sqrt (sub_pos.mpr hr.2).ne'
  · filter_upwards [hs] with r hr
    have hp := sub_pos.mpr hr.2
    exact div_ne_zero (by norm_num) (by positivity)
  · simpa [Function.comp_def] using (L.continuous.tendsto _).comp ((radial_continuous h hp).const_sub (gf a z))
  · exact root_zero
  · refine ((L.continuous.tendsto _).comp ((ht.const_mul 2).mul_const z)).congr' ?_
    filter_upwards with r
    simp only [Function.comp_apply,← mul_assoc]
    rw [show (2:ℂ) * ↑(√(1-r)) * deriv (gf a) (r*z) * z =
      (2*√(1-r)) • (deriv (gf a) (r*z)*z) by rw [Complex.real_smul]; push_cast; ring,
      map_smul,map_neg,smul_eq_mul,div_div_eq_mul_div]
    ring

theorem radial_cusp (h : Converges a z) (hp : 0 < ‖z‖)
    (ht : Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a) (r*z)) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun r : ℝ => (gf a z - gf a (r*z)) / (↑(√(1-r)):ℂ))
      (𝓝[<] 1) (𝓝 (2*c*z)) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (radial_project h hp Complex.reCLM ht)
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp (radial_project h hp Complex.imCLM ht)
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply,
    ← Complex.div_ofReal_re,← Complex.div_ofReal_im,Complex.re_add_im] using hr.add (hi.mul_const Complex.I)

theorem square_cusp (j : ℕ) :
    Tendsto (fun r : ℝ => (generating 2 (point 2 j) - generating 2 (r * point 2 j)) /
      (↑(√(1-r)):ℂ)) (𝓝[<] 1) (𝓝 (2*(↑(√π):ℂ)*transform 2 j)) := by
  have hp : 0 < ‖point 2 j‖ := (exp_pos _).trans_eq (norm_point _ _).symm
  have he := radial_cusp (square_size.closed (norm_point 2 j)) hp (square_deriv j)
  rwa [mul_assoc,div_mul_cancel₀ _ (norm_pos_iff.mp hp),← mul_assoc] at he

end

end Collatz.Boundary
