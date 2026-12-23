module

public import Collatz.Boundary.Cusp
public import Collatz.Polynomial.Main
public import Collatz.Polynomial.Cubics
public import Collatz.ShiftComparison.SquareOrder

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

open Powers Rates Collatz.Oscillation

variable {a : ℕ → ℝ} {z ξ c : ℂ} {r K : ℝ}


def Tracks (a : ℕ → ℝ) (K : ℝ) :=
  0 < K ∧ Tendsto (fun n => a n / survival 2 n) atTop (𝓝 K)

def transferError (a : ℕ → ℝ) (K : ℝ) (n : ℕ) :=
  ‖rescaled a n - K*rescaled (survival 2) n‖

lemma Tracks.error (h : Tracks a K) :
    Tendsto (fun n => rescaled a n - K*rescaled (survival 2) n) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := square_size
  have ht := (h.2.sub_const K)
  rw [sub_self] at ht
  refine (ht.zero_mul_isBoundedUnder_le (g := rescaled (survival 2))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hB))).congr' ?_
  obtain ⟨l,_,hl,_,hh⟩ := square_survival
  filter_upwards [hh] with n hn
  have hp := (mul_pos hl hn.1).trans_le hn.2.1
  unfold rescaled
  field_simp

lemma Tracks.regular (h : Tracks a K) : RegularSize a := by
  obtain ⟨B,hB⟩ := square_size
  apply bounded_of_close h.error
  refine ⟨‖K‖*B,fun n => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB n) (_root_.norm_nonneg _)

lemma Tracks.small (h : Tracks a K) :
    Tendsto (transferError a K) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp h.error

lemma Tracks.bdd (h : Tracks a K) : ∃ B : ℝ, ∀ n, ‖(transferError a K (n+1):ℂ)‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.small.norm.bddAbove_range
  refine ⟨B,fun n => ?_⟩
  rw [Complex.norm_real]
  exact hB (Set.mem_range_self _)

def budget (a : ℕ → ℝ) (K r : ℝ) := ∑' i, transferError a K (i+1) * rootWeight r i

lemma Tracks.budget_limit (h : Tracks a K) :
    Tendsto (fun r : ℝ => √(1-r)*budget a K r) (𝓝[<] 1) (𝓝 0) := by
  have he : HasMean (fun n => (transferError a K n:ℂ)) 0 := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (h.small.comp (tendsto_add_atTop_nat 1)).cesaro
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_sum,Complex.ofReal_natCast,div_eq_inv_mul,HasMean] using ht
  have hc := Complex.continuous_re.continuousAt.tendsto.comp (root_abel he h.bdd)
  simpa only [Function.comp_def,budget,← Complex.ofReal_mul,← Complex.ofReal_tsum,
    Complex.ofReal_re,mul_zero,Complex.zero_re] using hc

lemma Tracks.euler_bound (h : Tracks a K) (hx : ‖ξ‖ = 1)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    let z := (r:ℂ) * ((exp (rate 2):ℂ) * ξ)
    ‖z * (deriv (gf a) z - (K:ℂ)*deriv (generating 2) z)‖ ≤ budget a K r := by
  dsimp only
  rw [mul_sub,mul_left_comm _ (K:ℂ),h.regular.euler hx hr]
  change ‖_ - (K:ℂ)*(_ * deriv (gf (survival 2)) _)‖ ≤ _
  rw [square_size.euler hx hr]
  have hs := root_sum hr.1 hr.2
  have hb : Summable fun i => transferError a K (i+1) * rootWeight r i := by
    apply Complex.summable_ofReal.mp
    simp only [Complex.ofReal_mul]
    exact series_weighted (f := fun n => (transferError a K n:ℂ)) h.bdd hs
  refine HasSum.norm_le_of_bounded (((series_weighted (h.regular.twisted hx) hs).hasSum).sub
    (((series_weighted (square_size.twisted hx) hs).hasSum).mul_left (K:ℂ))) hb.hasSum ?_
  intro i
  rw [← mul_assoc,← sub_mul,norm_mul,modulated,modulated,← mul_assoc,← sub_mul,norm_mul,
    norm_pow,hx,one_pow,mul_one,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_of_nonneg (by have := hr.1; unfold rootWeight; positivity)]
  exact le_rfl

theorem Tracks.uniform (h : Tracks a K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ ξ : ℂ, ‖ξ‖ = 1 →
      let z := (r:ℂ)*((exp (rate 2):ℂ)*ξ)
      ‖(↑(√(1-r)):ℂ) * (deriv (gf a) z - (K:ℂ)*deriv (generating 2) z)‖ < ε := by
  have hp := exp_pos (rate 2)
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num),
    h.budget_limit.eventually (gt_mem_nhds (mul_pos (half_pos hp) he))] with r hr hb
  intro ξ hx
  have hr' : 0 < r := by linarith [hr.1]
  have hz : exp (rate 2)/2 ≤ ‖(r:ℂ)*((exp (rate 2):ℂ)*ξ)‖ := by
    rw [norm_mul,ray_norm hx,Complex.norm_of_nonneg hr'.le]
    nlinarith [hr.1]
  dsimp only
  apply lt_of_mul_lt_mul_left _ (half_pos hp).le
  refine lt_of_le_of_lt ?_ hb
  refine (mul_le_mul_of_nonneg_right hz (_root_.norm_nonneg _)).trans ?_
  rw [← norm_mul,mul_left_comm, norm_mul,Complex.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.euler_bound hx ⟨hr',hr.2⟩) (sqrt_nonneg _)

lemma Tracks.transmit (h : Tracks a K) (hx : ‖ξ‖ = 1)
    (ht : Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (generating 2)
      (r * ((exp (rate 2):ℂ)*ξ))) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a)
      (r * ((exp (rate 2):ℂ)*ξ))) (𝓝[<] 1) (𝓝 ((K:ℂ)*c)) := by
  apply (ht.const_mul (K:ℂ)).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.uniform he] with r hr
  rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg,dist_comm,dist_eq_norm,
    mul_left_comm (K:ℂ),← mul_sub]
  exact hr ξ hx

theorem Tracks.radial (h : Tracks a K) (j : ℕ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (gf a) (r * point 2 j))
      (𝓝[<] 1) (𝓝 ((K:ℂ) * ((↑(√π):ℂ)*transform 2 j / point 2 j))) := by
  exact h.transmit (norm_direction j) (square_deriv j)

theorem Tracks.unbounded (h : Tracks a K) (hz : ‖z‖ = exp (rate 2)) :
    UnboundedAt (deriv (gf a)) (exp (rate 2)) z :=
  derivative_large (fun j => ⟨_,mul_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne')
    (square_constant_ne j),h.radial j⟩) hz

theorem Tracks.circle (h : Tracks a K) : Circle a (exp (rate 2)) :=
  circle_of (exp_pos _) (fun _ hz => h.regular.inside hz.le)
    (fun _ hz => (h.unbounded hz).singular_deriv)

theorem Tracks.cusp (h : Tracks a K) (j : ℕ) :
    Tendsto (fun r : ℝ => (gf a (point 2 j) - gf a (r * point 2 j)) / (↑(√(1-r)):ℂ))
      (𝓝[<] 1) (𝓝 ((K:ℂ) * (2*(↑(√π):ℂ)*transform 2 j))) := by
  have hp : 0 < ‖point 2 j‖ := (exp_pos _).trans_eq (norm_point _ _).symm
  have he := radial_cusp (h.regular.closed (norm_point 2 j)) hp (h.radial j)
  convert he using 2
  have hn := norm_pos_iff.mp hp
  field_simp

open SquareProfile.Condition

theorem second_tracks {d : ℕ} (hd : 2 ≤ d) :
    Tracks (Local.actual (Local.shifted d 2) safe)
      (ShiftComparison.survivorCoeff d / (SquareProfile.D₂ * SquareProfile.A₂)) := by
  rw [(Local.shifted_two d).1]
  exact ⟨div_pos (ShiftComparison.survivor_pos _) (mul_pos SquareProfile.D₂_pos SquareProfile.A₂_pos),
    ShiftComparison.survival_ratio hd⟩

theorem strict_tracks {p : Polynomial ℤ} (hp : Local.Starts p)
    (hr : (Local.regularSet (Local.lift2 p)).Nonempty)
    {b : Local.R → ℝ} (hb : Local.Frequencies (Local.lift2 p) b)
    (h : ∀ x ∈ Local.active (Local.lift2 p), CriticalRate.threshold (b x) < Local.kappa (Local.lift2 p) x) :
    ∃ K, Tracks (Local.actual p safe) K := by
  obtain ⟨K,hK,ht⟩ := Local.strict_ratio hp hr hb h
  exact ⟨K,hK,ht⟩

theorem cubic_tracks : ∃ K, Tracks (Local.actual Local.cubic safe) K := by
  obtain ⟨K,hK,ht⟩ := Local.cubic_limits.1
  exact ⟨K,hK,ht⟩

theorem cubic_circle : Circle (Local.actual Local.cubic safe) (exp (rate 2)) :=
  cubic_tracks.elim fun _ h => h.circle

end

end Collatz.Boundary
