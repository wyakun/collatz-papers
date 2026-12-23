module

public import Collatz.Boundary.Conditional
public import Collatz.Boundary.Transfer
public import Collatz.Boundary.Holder
public import Collatz.Boundary.Spectrum

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

open Powers Rates Collatz.Oscillation

variable {a : ℕ → ℝ} {z ξ c : ℂ} {r K : ℝ}


open scoped ComplexConjugate

lemma direction_pow (j : ℕ) : direction 1 ^ j = direction j := by
  rw [direction_phase j,character_phase]

lemma orbit_negative (j : ℕ) : direction 1 ^ (-(j:ℤ)) = conj (direction j) := by
  rw [zpow_neg,zpow_natCast,direction_pow,Complex.inv_eq_conj (norm_direction _)]

lemma gf_conj (a : ℕ → ℝ) (z : ℂ) : conj (gf a z) = gf a (conj z) := by
  simp only [gf,Complex.conj_tsum,map_mul,map_pow,Complex.conj_ofReal]

lemma mean_conj {f : ℕ → ℝ} (h : HasMean (fun n => (f n:ℂ)*ξ^n) c) :
    HasMean (fun n => (f n:ℂ)*(conj ξ)^n) (conj c) := by
  unfold HasMean at *
  simpa only [Function.comp_def,map_div₀,map_sum,map_mul,map_pow,Complex.conj_ofReal,
    Complex.conj_natCast] using (Complex.continuous_conj.tendsto c).comp h

variable {d : ℕ}

theorem higher_negative (hd : 3 ≤ d) (j : ℕ) :
    Tendsto (fun r : ℝ => (1-(r:ℂ))*generating d (r * conj (point d j)))
      (𝓝[<] 1) (𝓝 (conj (transform d j))) := by
  have he : generating d = gf (survival d) := rfl
  simpa only [he,Function.comp_def,map_mul,map_sub,map_one,Complex.conj_ofReal,gf_conj]
    using (Complex.continuous_conj.tendsto _).comp (radial_limit hd j)

theorem square_negative (j : ℕ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (generating 2) (r * conj (point 2 j)))
      (𝓝[<] 1) (𝓝 ((↑(√π):ℂ)*conj (transform 2 j) / conj (point 2 j))) := by
  have hm : HasMean (modulated (survival 2) (conj (direction j))) (conj (transform 2 j)) := by
    apply mean_conj
    simpa only [HasMean,rescaled_square,twist] using twisted_average (d := 2) le_rfl j
  rw [point,map_mul,Complex.conj_ofReal]
  exact square_size.limit (by rw [Complex.norm_conj,norm_direction]) hm

theorem conditional_negative (hd : 2 ≤ d) (j : ℕ) :
    Tendsto (fun r : ℝ => (clock d r:ℂ)*gf (conditional d) (r*conj (direction j)))
      (𝓝[<] 1) (𝓝 (conj (curveCoeff d j))) := by
  simpa only [Function.comp_def,map_mul,Complex.conj_ofReal,gf_conj]
    using (Complex.continuous_conj.tendsto _).comp (conditional_radial hd j)

theorem conditional_off (hd : 2 ≤ d) (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ) :
    Tendsto (fun r : ℝ => (clock d r:ℂ)*gf (conditional d) (r*ξ)) (𝓝[<] 1) (𝓝 0) := by
  apply radial_of_ratio hd hx
  apply outside_mean (u := fun n => (ratio d n:ℂ)) (F := fun x => (curve d x:ℂ))
    (M := ceiling d) hx ho (curve_int hd).ofReal
  · intro x _
    rw [Complex.norm_of_nonneg (curve_pos hd _).le]
    exact (curve_bounds hd _).2
  · filter_upwards [curve_ae hd] with x h
    exact Complex.continuous_ofReal.continuousAt.comp h
  · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (ratio_limit hd)
  · intro n; rfl

theorem Tracks.off (h : Tracks a K) (hx : ‖ξ‖ = 1) (ho : OffOrbit ξ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a) (r * ((exp (rate 2):ℂ)*ξ)))
      (𝓝[<] 1) (𝓝 0) := by
  simpa only [mul_zero] using h.transmit hx (square_off hx ho)

theorem Tracks.negative (h : Tracks a K) (j : ℕ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a) (r * conj (point 2 j)))
      (𝓝[<] 1) (𝓝 ((K:ℂ)*((↑(√π):ℂ)*conj (transform 2 j) / conj (point 2 j)))) := by
  have he := square_negative j
  rw [point,map_mul,Complex.conj_ofReal] at he ⊢
  exact h.transmit (by rw [Complex.norm_conj,norm_direction]) he

theorem cusp_negative {C : ℂ}
    (ht : Tendsto (fun r : ℝ => (gf a z - gf a (r*z)) / (↑(√(1-r)):ℂ))
      (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun r : ℝ => (gf a (conj z) - gf a (r*conj z)) / (↑(√(1-r)):ℂ))
      (𝓝[<] 1) (𝓝 (conj C)) := by
  simpa only [Function.comp_def,map_div₀,map_mul,map_sub,Complex.conj_ofReal,gf_conj]
    using (Complex.continuous_conj.tendsto _).comp ht
theorem Tracks.holder (h : Tracks a K) (hn : ∀ n, 0 ≤ a n) :
    ∃ H : ℝ, 0 < H ∧ ∀ z w : ℂ, ‖z‖ ≤ exp (rate 2) →
    ‖w‖ ≤ exp (rate 2) → ‖gf a z - gf a w‖ ≤ H*√(dist z w) :=
  holder_of_cusp h.regular hn (h.cusp 0)

theorem Tracks.sharp (h : Tracks a K) (hz : ‖z‖ = exp (rate 2)) {ε β : ℝ}
    (he : 0 < ε) (hb : 1/2 < β) (M : ℝ) :
    ∃ x y : ℂ, ‖x‖ ≤ exp (rate 2) ∧ ‖y‖ ≤ exp (rate 2) ∧
      dist x z < ε ∧ dist y z < ε ∧ M*(dist x y)^β < ‖gf a x - gf a y‖ := by
  apply cusp_sharp (exp_pos _) hz he hb M
  intro j
  exact ⟨_,mul_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne') (mul_ne_zero
    (by exact_mod_cast (by positivity : 2*√π ≠ 0)) (transform_ne le_rfl j)),h.cusp j⟩

theorem RegularSize.uniform (h : RegularSize a) :
    TendstoUniformlyOn (fun t : Finset ℕ => fun z : ℂ =>
        ∑ n ∈ t, (a (n+1):ℂ) * z^(n+1)) (gf a) atTop {z : ℂ | ‖z‖ ≤ exp (rate 2)} :=
  tendstoUniformlyOn_tsum (f := fun (n : ℕ) (z : ℂ) => (a (n+1):ℂ) * z^(n+1))
    (Summable.norm (h.closed norm_radius)) (fun n _ hz => term_bound _ n
      ((show _ ≤ exp (rate 2) from hz).trans_eq norm_radius.symm))
lemma actual_nonnegative (p : Polynomial ℤ) (n : ℕ) :
    0 ≤ Local.actual p SquareProfile.Condition.safe n := by
  unfold Local.actual Local.mean
  exact div_nonneg (sum_nonneg fun _ _ => by dsimp only; split <;> norm_num) (by positivity)

theorem RegularSize.cusp_zero (h : RegularSize a) (hx : ‖ξ‖ = 1)
    (ht : Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a)
      (r * ((exp (rate 2):ℂ)*ξ))) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun r : ℝ => (gf a ((exp (rate 2):ℂ)*ξ) - gf a (r*((exp (rate 2):ℂ)*ξ))) /
      (↑(√(1-r)):ℂ)) (𝓝[<] 1) (𝓝 0) := by
  simpa only [mul_zero,zero_mul] using
    radial_cusp (h.closed (ray_norm hx)) ((exp_pos _).trans_eq (ray_norm hx).symm) ht

end

end Collatz.Boundary
