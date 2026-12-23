module

public import Collatz.Boundary.ConditionalFourier
public import Collatz.Boundary.Square

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

def ratioTwist (d j t : ℕ) := (ratio d t : ℂ) * direction j ^ t

lemma ratioProjected (hd : 2 ≤ d) (j : ℕ) (L : ℂ →L[ℝ] ℝ) :
    Tendsto (avg fun i => L (ratioTwist d j (i+1))) atTop (𝓝 (L (curveCoeff d j))) := by
  let f (x : ℝ) := (curve d x : ℂ) * character j x
  have hi : Integrable f uniformLaw := curve_char hd j
  have ha : Averaged fun x => L (f x) := by
    apply averaged (M := ‖L‖ * (ceiling d))
    · intro x _
      rw [← Real.norm_eq_abs]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hp : 0 < curve d x := curve_pos hd _
      simpa only [f,norm_mul,norm_character,mul_one,Complex.norm_real,
        norm_of_nonneg hp.le] using (curve_bounds hd x).2
    · filter_upwards [curve_ae hd] with x hx
      have hp : ContinuousAt (curve d) x := hx
      exact L.continuous.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp hp).mul
        (continuous_character j).continuousAt)
  have he : Tendsto (fun t => ratioTwist d j t - f (phase t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [ratioTwist,f,← character_phase,← sub_mul,norm_mul,norm_character,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (ratio_limit hd)
  have hh := (L.continuous.tendsto 0).comp he
  simp only [Function.comp_def,map_sub,map_zero] at hh
  have ht := avg_transfer hh ha
  rw [L.integral_comp_comm hi] at ht
  exact ht

lemma ratioTwisted_average (hd : 2 ≤ d) (j : ℕ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ratioTwist d j (i+1)) / (n:ℂ))
      atTop (𝓝 (curveCoeff d j)) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (ratioProjected hd j Complex.reCLM)
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp (ratioProjected hd j Complex.imCLM)
  have h := hr.add (hi.mul_const Complex.I)
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,avg,← Complex.re_sum,← Complex.im_sum,
    ← Complex.div_ofReal_re,← Complex.div_ofReal_im,Complex.re_add_im,Complex.ofReal_natCast]


lemma ratio_bounded (hd : 2 ≤ d) : ∃ B : ℝ, ∀ n, ‖ratio d n‖ ≤ B := by
  apply bounded_of_close (ratio_limit hd)
  exact ⟨ceiling d,fun n => by rw [Real.norm_of_nonneg (curve_pos hd _).le]; exact
    (curve_bounds hd _).2⟩

theorem conditional_inside (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ < 1) :
    Converges (conditional d) z := by
  obtain ⟨B,hB⟩ := ratio_bounded hd
  refine Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (_root_.norm_nonneg z) hz)).mul_left B) ?_
  intro i
  rw [norm_mul,Complex.norm_real,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (hB (i+1))
  rw [ratio,conditional]
  split
  · rw [mul_div_assoc,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (↑(i+1):ℝ))]
    exact le_mul_of_one_le_left (_root_.norm_nonneg _) (by norm_cast; omega)
  · rfl

def clock (d : ℕ) (r : ℝ) := if d = 2 then (-log (1-r))⁻¹ else 1-r

lemma clock_limit (d : ℕ) : Tendsto (clock d) (𝓝[<] 1) (𝓝 0) := by
  unfold clock
  by_cases h : d = 2
  · simp only [h,ite_true]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp clock_zero))
  · simp only [h,ite_false]
    exact clock_zero.mono_right nhdsWithin_le_nhds

lemma radial_of_ratio (hd : 2 ≤ d) {ξ c : ℂ} (hx : ‖ξ‖ = 1)
    (ht : HasMean (fun n => (ratio d n:ℂ)*ξ^n) c) :
    Tendsto (fun r : ℝ => (clock d r:ℂ) * gf (conditional d) (r*ξ)) (𝓝[<] 1) (𝓝 c) := by
  have hb : ∃ B : ℝ, ∀ n : ℕ, ‖(ratio d (n+1):ℂ)*ξ^(n+1)‖ ≤ B := by
    obtain ⟨B,hB⟩ := ratio_bounded hd
    exact ⟨B,fun n => by simpa [hx] using hB (n+1)⟩
  by_cases h : d = 2
  · refine (log_abel ht hb).congr' (Eventually.of_forall fun r => ?_)
    simp only [clock,h,ite_true,gf]
    congr 1
    apply tsum_congr
    intro i
    simp only [ratio,conditional,logWeight,ite_true]
    push_cast
    have hi : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : i+1 ≠ 0)
    rw [mul_pow]
    field_simp
  · have he (r : ℝ) (i : ℕ) :
        (ratio d (i+1):ℂ)*ξ^(i+1) * (r:ℂ)^(i+1) =
          (conditional d (i+1):ℂ) * ((r:ℂ)*ξ)^(i+1) := by
      simp only [ratio,conditional,h,ite_false,mul_pow]
      ring
    have ha := cesaro_abel (f := fun n => (ratio d n:ℂ)*ξ^n) ht (by
      intro r hr hl
      simp only [he]
      exact conditional_inside hd (by rw [norm_mul,hx,mul_one,Complex.norm_of_nonneg hr.le]; exact hl))
    simpa only [clock,h,ite_false,Complex.ofReal_sub,Complex.ofReal_one,he,gf] using ha

theorem conditional_radial (hd : 2 ≤ d) (j : ℕ) :
    Tendsto (fun r : ℝ => (clock d r:ℂ) * gf (conditional d) (r*direction j))
      (𝓝[<] 1) (𝓝 (curveCoeff d j)) := by
  exact radial_of_ratio hd (norm_direction j) (ratioTwisted_average hd j)

theorem conditional_unbounded (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ = 1) :
    UnboundedAt (gf (conditional d)) 1 z := by
  apply dense_large zero_lt_one (clock_limit d) _ hz
  intro j
  simp only [Complex.ofReal_one,one_mul]
  exact ⟨_,curveCoeff_ne hd j,conditional_radial hd j⟩

theorem conditional_circle (hd : 2 ≤ d) : Circle (conditional d) 1 :=
  circle_of zero_lt_one (fun _ => conditional_inside hd)
    (fun _ hz => (conditional_unbounded hd hz).singular)

end

end Collatz.Boundary
