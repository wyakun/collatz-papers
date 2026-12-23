module

public import Collatz.Boundary.Cusp

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

open Powers Rates Collatz.Oscillation

variable {a : ℕ → ℝ} {z ξ c : ℂ} {r K : ℝ}


variable {R δ A : ℝ}

lemma power_difference (hp : 0 < R) (hz : ‖z‖ ≤ R) (hw : ‖ξ‖ ≤ R)
    (hd : 0 ≤ δ) (ha : 0 < A) (he : ‖z-ξ‖ ≤ A*δ*R)
    (n : ℕ) : ‖z^n-ξ^n‖ ≤ (2+A)*(1-((1+δ)⁻¹)^n)*R^n := by
  have hn (n : ℕ) : ‖z^n-ξ^n‖ ≤ A*(n*δ)*R^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show z^(n+1)-ξ^(n+1) = z*(z^n-ξ^n)+(z-ξ)*ξ^n by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_pow]
      refine (add_le_add (mul_le_mul hz ih (_root_.norm_nonneg _) hp.le)
        (mul_le_mul he (pow_le_pow_left₀ (_root_.norm_nonneg _) hw n)
          (by positivity) (by positivity))).trans_eq ?_
      push_cast
      ring
  have hb : ‖z^n-ξ^n‖ ≤ 2*R^n := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,two_mul]
    exact add_le_add (pow_le_pow_left₀ (by positivity) hz n)
      (pow_le_pow_left₀ (by positivity) hw n)
  have hm : (1-((1+δ)⁻¹)^n)*(1+n*δ) ≥ n*δ := by
    have hl := one_add_mul_le_pow (show -2 ≤ δ by linarith) n
    have hu : ((1+δ)^n)⁻¹ * (1+n*δ) ≤ 1 :=
      (inv_mul_le_iff₀ (by positivity)).mpr (by simpa)
    rw [inv_pow,sub_mul]
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 1+n*δ)
  calc
    _ ≤ A*(n*δ)*R^n + 2*R^n*(n*δ) := by
      rw [mul_one_add]
      exact add_le_add (hn n) (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = (2+A)*R^n*(n*δ) := by ring
    _ ≤ (2+A)*R^n*((1-((1+δ)⁻¹)^n)*(1+n*δ)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

lemma Converges.series (h : Converges a z) :
    HasSum (fun n : ℕ => (a (n+1):ℂ) * z^(n+1)) (gf a z) := Summable.hasSum h

lemma series_difference (hp : 0 < R) (hz : ‖z‖ ≤ R) (hw : ‖ξ‖ ≤ R)
    (hd : 0 < δ) (ha : 0 < A) (he : ‖z-ξ‖ ≤ A*δ*R)
    (hc : Converges a (R:ℂ)) (hn : ∀ n, 0 ≤ a n) :
    ‖gf a z - gf a ξ‖ ≤ (2+A)*‖gf a R - gf a (((1+δ)⁻¹:ℝ)* (R:ℂ))‖ := by
  have hx := Complex.norm_of_nonneg hp.le
  have ht := radial_in hx hp (show (1+δ)⁻¹ ∈ Set.Ioo (0:ℝ) 1 from
    ⟨by positivity,inv_lt_one_of_one_lt₀ (by linarith)⟩)
  have hb := Complex.hasSum_re (hc.series.sub (hc.mono (ht.trans_eq hx.symm).le).series)
  refine le_trans (HasSum.norm_le_of_bounded
    ((hc.mono (hz.trans_eq hx.symm)).series.sub (hc.mono (hw.trans_eq hx.symm)).series)
    (hb.mul_left (2+A)) ?_) (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))
  intro i
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (hn _)]
  refine (mul_le_mul_of_nonneg_left (power_difference hp hz hw hd.le ha he _) (hn _)).trans_eq ?_
  simp only [← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.ofReal_re,mul_pow]
  ring

lemma holder_of_cusp (hr : RegularSize a) (hn : ∀ n, 0 ≤ a n)
    (hc : Tendsto (fun r : ℝ => (gf a (point 2 0) - gf a (r * point 2 0)) /
      (↑(√(1-r)):ℂ)) (𝓝[<] 1) (𝓝 c)) : ∃ H : ℝ, 0 < H ∧ ∀ z w : ℂ, ‖z‖ ≤ exp (rate 2) →
    ‖w‖ ≤ exp (rate 2) → ‖gf a z - gf a w‖ ≤ H*√(dist z w) := by
  let R := exp (rate 2)
  have hp : 0 < R := exp_pos _
  let B := ‖c‖+1
  have hb : 0 < B := by unfold B; positivity
  have ht := hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  rw [show point 2 0 = (R:ℂ) by simp [point,direction,character,freq,R]] at ht
  obtain ⟨u,hu,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  let A := 3/(1-u)
  have hu' := sub_pos.mpr (show u < 1 from hu)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨(2+A)*B / √(A*R),by positivity,fun z w hz hw => ?_⟩
  by_cases he : z = w
  · simp [he]
  let δ := dist z w / (A*R)
  have hd : 0 < δ := div_pos (dist_pos.mpr he) (by positivity)
  have hd' : ‖z-w‖ = A*δ*R := by unfold δ; rw [dist_eq_norm]; field_simp
  have huδ : δ < 1-u := by
    apply (div_lt_iff₀ (by positivity : 0 < A*R)).mpr
    rw [dist_eq_norm,show (1-u)*(A*R) = 3*R by unfold A; field_simp]
    exact (norm_sub_le z w).trans_lt (by change ‖z‖ ≤ R at hz; change ‖w‖ ≤ R at hw; linarith)
  let t := (1+δ)⁻¹
  have hδ : 1-t ≤ δ := by
    have hm : 1-δ ≤ t := by
      rw [show t = 1 / (1+δ) by rw [one_div]]
      exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hlt : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hf : ‖(gf a R - gf a (t*(R:ℂ))) / (↑(√(1-t)):ℂ)‖ < B :=
    hs (show t ∈ Set.Ioo u 1 from ⟨by linarith,hlt⟩)
  rw [norm_div,Complex.norm_of_nonneg (sqrt_nonneg _)] at hf
  have hv := (div_lt_iff₀ (sqrt_pos_of_pos (sub_pos.mpr hlt))).mp hf
  refine (series_difference hp hz hw hd ha hd'.le (hr.closed norm_radius) hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (hv.le.trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt hδ) hb.le)) (by positivity : 0 ≤ 2+A)).trans_eq ?_
  unfold δ
  rw [sqrt_div dist_nonneg]
  ring

theorem square_holder : ∃ H : ℝ, 0 < H ∧ ∀ z w : ℂ, ‖z‖ ≤ exp (rate 2) →
    ‖w‖ ≤ exp (rate 2) → ‖generating 2 z - generating 2 w‖ ≤ H*√(dist z w) :=
  holder_of_cusp square_size (fun _ => by unfold survival; positivity) (square_cusp 0)

lemma cusp_sharp {F : ℂ → ℂ} (hp : 0 < R) (hz : ‖z‖ = R) {ε β : ℝ}
    (he : 0 < ε) (hb : 1/2 < β) (K : ℝ)
    (h : ∀ j, ∃ c : ℂ, c ≠ 0 ∧ Tendsto
      (fun r : ℝ => (F ((R:ℂ)*direction j) - F (r*((R:ℂ)*direction j))) /
        (↑(√(1-r)):ℂ)) (𝓝[<] 1) (𝓝 c)) :
    ∃ x y : ℂ, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ dist x z < ε ∧ dist y z < ε ∧
      K*(dist x y)^β < ‖F x - F y‖ := by
  obtain ⟨j,hj⟩ := directions hz (half_pos he)
  let x := (R:ℂ)*direction j
  have hx : ‖x‖ = R := by
    change ‖(R:ℂ)*direction j‖ = _
    rw [norm_mul,norm_direction,mul_one,Complex.norm_of_nonneg hp.le]
  obtain ⟨c,hc,ht⟩ := h j
  have hl : Tendsto (fun r : ℝ => K*((1-r)^(β-1/2) * R^β)) (𝓝[<] 1) (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const (sub_pos.mpr hb).le).tendsto (0:ℝ))
    rw [zero_rpow (sub_pos.mpr hb).ne'] at hh
    have hv : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto
        (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1)).const_sub 1)
    simpa using (((hh.comp hv).mul_const (R^β)).const_mul K)
  obtain ⟨r,hr,ha,hb'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).and
    (((Metric.tendsto_nhds.mp (approaching x)) _ (half_pos he)).and
      (hl.eventually_lt ht.norm (norm_pos_iff.mpr hc)))).exists
  refine ⟨x,_,hx.le,(radial_in hx hp hr).le,hj.trans (half_lt_self he),
    (dist_triangle _ x z).trans_lt ((add_lt_add ha hj).trans_eq (add_halves ε)),?_⟩
  have hr' := sub_pos.mpr hr.2
  rw [dist_eq_norm,← one_sub_mul,norm_mul,hx,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg hr'.le,mul_rpow hr'.le hp.le]
  rw [rpow_sub hr',norm_div,Complex.norm_of_nonneg (sqrt_nonneg _),sqrt_eq_rpow,
    div_mul_eq_mul_div,← mul_div_assoc] at hb'
  exact (div_lt_div_iff_of_pos_right (rpow_pos_of_pos hr' _)).mp hb'

theorem square_sharp (hz : ‖z‖ = exp (rate 2)) {ε β : ℝ}
    (he : 0 < ε) (hb : 1/2 < β) (K : ℝ) :
    ∃ x y : ℂ, ‖x‖ ≤ exp (rate 2) ∧ ‖y‖ ≤ exp (rate 2) ∧
      dist x z < ε ∧ dist y z < ε ∧ K*(dist x y)^β < ‖generating 2 x - generating 2 y‖ := by
  apply cusp_sharp (exp_pos _) hz he hb K
  intro j
  exact ⟨_,mul_ne_zero (by exact_mod_cast (by positivity : 2*√π ≠ 0)) (transform_ne le_rfl j),
    square_cusp j⟩

end

end Collatz.Boundary
