module

public import Collatz.Boundary.Circle
public import Collatz.Boundary.SquareRoot
public import Collatz.Boundary.Main

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

open Powers Rates Collatz.Oscillation

variable {a : ℕ → ℝ} {z ξ c : ℂ} {r K : ℝ}

def rescaled (a : ℕ → ℝ) (n : ℕ) :=
  √(n:ℝ)^3 * exp (rate 2)^n * a n

def RegularSize (a : ℕ → ℝ) := ∃ B : ℝ, ∀ n, ‖rescaled a n‖ ≤ B

def modulated (a : ℕ → ℝ) (ξ : ℂ) (n : ℕ) := (rescaled a n:ℂ)*ξ^n

lemma rescaled_square (n : ℕ) : rescaled (survival 2) n = scaled 2 n := by
  simp only [rescaled,scaled,scaleP,ite_true,SquareProfile.time,exp_nat_mul]

lemma bounded_profile : ∃ B : ℝ, ∀ n, ‖profile 2 (SquareProfile.phase n)‖ ≤ B := by
  refine ⟨factorL 2 / factorA 2 * ceiling 2,fun n => ?_⟩
  have hp : 0 < profile 2 (SquareProfile.phase n) :=
    mul_pos (highCurve_pos le_rfl _) (curve_pos le_rfl _)
  rw [Real.norm_of_nonneg hp.le]
  exact (profile_bounds le_rfl (phase_pos _).le (SquareProfile.phase_lt _)).2

lemma bounded_of_close {f g : ℕ → ℝ} (h : Tendsto (fun n => f n - g n) atTop (𝓝 0))
    (hg : ∃ B : ℝ, ∀ n, ‖g n‖ ≤ B) : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B := by
  obtain ⟨C,hC⟩ := h.norm.bddAbove_range
  obtain ⟨B,hB⟩ := hg
  refine ⟨C+B,fun n => ?_⟩
  exact (norm_le_norm_sub_add (f n) (g n)).trans
    (add_le_add (hC (Set.mem_range_self n)) (hB n))

theorem square_size : RegularSize (survival 2) := by
  unfold RegularSize
  simp_rw [rescaled_square]
  exact bounded_of_close (scaled_survival le_rfl) bounded_profile

lemma RegularSize.twisted (h : RegularSize a) (hx : ‖ξ‖ = 1) :
    ∃ B : ℝ, ∀ n, ‖modulated a ξ (n+1)‖ ≤ B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun n => ?_⟩
  rw [modulated,norm_mul,norm_pow,hx,one_pow,mul_one,Complex.norm_real]
  exact hB _

lemma RegularSize.closed (h : RegularSize a) (hz : ‖z‖ = exp (rate 2)) : Converges a z := by
  obtain ⟨B,hB⟩ := h
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < (1/2:ℝ)*↑(3:ℕ) by norm_num))
  refine Summable.of_norm_bounded (hs.mul_left B) ?_
  intro n
  rw [norm_mul,norm_pow,hz,Complex.norm_real,Real.rpow_mul_natCast (by positivity),
    ← sqrt_eq_rpow,← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  have he := hB (n+1)
  rw [rescaled,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ √(↑(n+1):ℝ)^3),
    Real.norm_of_nonneg (by positivity : 0 ≤ exp (rate 2)^(n+1))] at he
  convert he using 1
  ring

lemma ray_norm (hx : ‖ξ‖ = 1) : ‖(exp (rate 2):ℂ)*ξ‖ = exp (rate 2) := by
  rw [norm_mul,hx,mul_one,Complex.norm_real,norm_of_nonneg (exp_pos _).le]

lemma RegularSize.euler (h : RegularSize a) (hx : ‖ξ‖ = 1) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    let z := (r:ℂ) * ((exp (rate 2):ℂ) * ξ)
    z * deriv (gf a) z = ∑' i, modulated a ξ (i+1) * (rootWeight r i:ℂ) := by
  have hn := ray_norm hx
  dsimp only
  rw [Converges.euler (h.closed hn) ((radial_in hn (exp_pos _) hr).trans_eq hn.symm)]
  apply tsum_congr
  intro i
  have hv : (↑(√((i:ℝ)+1)):ℂ)^2 = (i:ℂ)+1 := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  have hs : (↑(√((i:ℝ)+1)):ℂ) ≠ 0 := by exact_mod_cast (by positivity : √((i:ℝ)+1) ≠ 0)
  unfold modulated rescaled rootWeight
  push_cast
  simp only [mul_pow]
  have hc : (↑(√((i:ℝ)+1)):ℂ)^3 = ((i:ℂ)+1) * ↑(√((i:ℝ)+1)) := by rw [pow_succ,hv]
  rw [hc]
  field_simp

lemma RegularSize.limit (h : RegularSize a) (hx : ‖ξ‖ = 1)
    (hc : HasMean (modulated a ξ) c) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a) (r * ((exp (rate 2):ℂ)*ξ)))
      (𝓝[<] 1) (𝓝 ((↑(√π):ℂ)*c / ((exp (rate 2):ℂ)*ξ))) := by
  have hz := norm_pos_iff.mp ((exp_pos _).trans_eq (ray_norm hx).symm)
  have ht := (root_abel hc (h.twisted hx)).div (approaching _) hz
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  have he := h.euler hx hr
  dsimp only at he
  rw [Pi.div_apply,← he]
  have hn := Complex.ofReal_ne_zero.mpr hr.1.ne'
  rw [mul_left_comm, mul_div_cancel_left₀ _ (mul_ne_zero hn hz)]

theorem square_deriv (j : ℕ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (generating 2) (r * point 2 j))
      (𝓝[<] 1) (𝓝 ((↑(√π):ℂ)*transform 2 j / point 2 j)) := by
  apply square_size.limit (norm_direction j)
  simp only [HasMean,modulated,rescaled_square]
  exact twisted_average le_rfl j


lemma norm_radius : ‖(exp (rate 2):ℂ)‖ = exp (rate 2) := by
  rw [Complex.norm_real,norm_of_nonneg (exp_pos _).le]

lemma RegularSize.inside (h : RegularSize a) (hz : ‖z‖ ≤ exp (rate 2)) : Converges a z :=
  (h.closed norm_radius).mono (hz.trans_eq norm_radius.symm)

lemma derivative_large (h : ∀ j, ∃ c : ℂ, c ≠ 0 ∧ Tendsto
    (fun r : ℝ => (↑(√(1-r)):ℂ)*deriv (gf a) (r * point 2 j)) (𝓝[<] 1) (𝓝 c))
    (hz : ‖z‖ = exp (rate 2)) : UnboundedAt (deriv (gf a)) (exp (rate 2)) z :=
  dense_large (exp_pos _) root_zero h hz

lemma square_constant_ne (j : ℕ) :
    (↑(√π):ℂ)*transform 2 j / point 2 j ≠ 0 :=
  div_ne_zero (mul_ne_zero (by exact_mod_cast (by positivity : √π ≠ 0)) (transform_ne le_rfl j))
    (norm_pos_iff.mp ((exp_pos _).trans_eq (ray_norm (norm_direction j)).symm))

theorem square_unbounded (hz : ‖z‖ = exp (rate 2)) :
    UnboundedAt (deriv (generating 2)) (exp (rate 2)) z :=
  derivative_large (a := survival 2) (fun j => ⟨_,square_constant_ne j,square_deriv j⟩) hz

theorem square_circle : Circle (survival 2) (exp (rate 2)) :=
  circle_of (exp_pos _) (fun _ hz => square_size.inside hz.le)
    (fun _ hz => (square_unbounded hz).singular_deriv)

end

end Collatz.Boundary
