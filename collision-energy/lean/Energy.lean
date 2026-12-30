import Energy.Adic.Tilted
import Energy.Adic.Mixed
import Energy.Adic.Tail
import Energy.Projection.Numeric
import Energy.Edge.Kolmogorov
import Energy.Distribution
import Energy.Gaps
import Energy.Small
import Energy.Fourier
import Energy.Increment.Integral
import Energy.Increment.Lattice
import Energy.Increment.Sign
import Energy.Entropy.Bounds
import Energy.Entropy.Law
import Energy.Front.Estimate

/-!
# Exact collision energy and increment asymptotics for the ternary Syracuse law

Public statements of the main results. The pinned proof of fine-scale
mixing enters through Energy.Tao. Energy.Moment.Upgrade proves the uniform
moment bound. No tail theorem or asymptotic estimate is assumed here.
-/

namespace Energy.Results
noncomputable section
open Filter Topology MeasureTheory Height

theorem moments : PairMoment := pairMoment_of_mixing verified_mixing

theorem density_law :
    (∀ᵐ x ∂Adic.haar, 0 ≤ Adic.density x) ∧
    Integrable Adic.density Adic.haar ∧
    (∫ x, Adic.density x ∂Adic.haar) = 1 ∧
    (∀ d v, (∫ x in Adic.cylinder d v, Adic.density x ∂Adic.haar) = prob d v) ∧
    (∀ᵐ x ∂Adic.haar, Tendsto (fun n => Adic.layer n x) atTop (𝓝 (Adic.density x))) ∧
    Rapid (fun n => ∫ x, |Adic.density x - Adic.layer n x| ∂Adic.haar) :=
  ⟨Adic.density_nonneg verified_mixing, Adic.density_integrable verified_mixing,
   Adic.density_integral verified_mixing, Adic.density_cylinder verified_mixing,
   Adic.layer_limit verified_mixing, Adic.l1_rapid verified_mixing⟩

theorem products :
    ∃ δ : ℝ, 0 < δ ∧ Adic.Strong (1+δ) Adic.mixedLayer Adic.mixed ∧
      Adic.Strong (1+δ) Adic.offLayer Adic.offLimit ∧
      (∀ᵐ x ∂Adic.haar, Tendsto (fun n => Adic.mixedLayer n x) atTop (𝓝 (Adic.mixed x))) ∧
      (∀ᵐ x ∂Adic.haar, Tendsto (fun n => Adic.offLayer n x) atTop (𝓝 (Adic.offLimit x))) ∧
      ∃ C : ℝ, ∀ n, rowMean n (fun i => pair n i ^ (1+δ)) +
        rowMean (n+1) (fun i => off n i ^ (1+δ)) ≤ C := by
  obtain ⟨δ,hδ,hr,_⟩ := mixed_powers verified_mixing
  have hp : 1 ≤ 1+δ := by linarith
  obtain ⟨h₁,h₂⟩ := Adic.strong_both verified_mixing hp hr
  obtain ⟨B,_,h⟩ := higher_uniform hr
  refine ⟨δ,hδ,h₁,h₂,Adic.mixed_exists verified_mixing,Adic.off_exists verified_mixing,
    B + 2^(1+δ)/3 * B,fun n => ?_⟩
  exact add_le_add (h n) ((off_power hp n).trans (mul_le_mul_of_nonneg_left (h n) (by positivity)))

theorem slope_formula :
    0 < slope ∧ slope = 2 * drift * kappa ∧
    Integrable Adic.mixed Adic.haar ∧ Integrable Adic.offLimit Adic.haar ∧
    slope = (2/3) * (∫ z, Adic.density z * Adic.density (3*z+1) ∂Adic.haar) ∧
    slope = ∫ z, Adic.offLimit z ∂Adic.haar :=
  ⟨slope_pos verified_mixing moments, exact_slope, Adic.slope_identities verified_mixing⟩

theorem scalar_expansion :
    Rapid (fun n => increment n - slope) ∧
    Rapid (fun n => collision n - (slope*n + intercept)) ∧
    Summable (fun n => |increment n - slope|) ∧
    Tendsto increment atTop (𝓝 slope) ∧
    Tendsto (fun n : ℕ => collision n / n) atTop (𝓝 slope) :=
  ⟨increments_rapid verified_mixing moments, energy_rapid verified_mixing moments,
   (increments_rapid verified_mixing moments).summable.abs,
   increments_limit verified_mixing moments, energy_limit verified_mixing moments⟩

theorem primitive_expansion : Rapid (fun n => primitiveEnergy n - slope) := by
  simp only [primitive_parseval]
  exact scalar_expansion.1

theorem square_transport :
    Rapid transportError ∧ Rapid projectionError ∧ ∀ d k : ℕ,
      gap (d+1+k) (wave (d+k)) (walk (1/4) (d+1) k (wave d)) ≤ transportError d ∧
      gap k (coarse (d+k+1) k (wave (d+k))) (fun v => slope * tilt k v) ≤
        projectionError d :=
  ⟨transport_rapid verified_mixing moments, projection_rapid verified_mixing moments,
    fun d k => ⟨transport verified_mixing moments d k, projected_wave verified_mixing moments d k⟩⟩

theorem local_expansion :
    Rapid (tail projectionError) ∧ ∀ m : ℕ,
      rowMean m (localConstant m) = slope*m + intercept ∧
      gap m (localConstant m) (densitySq m) ≤ tail projectionError 0 ∧
      (∀ v, Summable (fun d => localChange m d v)) ∧
      ∀ d : ℕ, gap m (observed m d) (fun v => linearRow m d v + localConstant m v)
        ≤ tail projectionError d :=
  ⟨square_transport.2.1.absoluteTail, fun m =>
    ⟨local_constant_mean verified_mixing moments m, local_constant_bound verified_mixing moments m,
     local_summable verified_mixing moments m, Energy.local_expansion verified_mixing moments m⟩⟩

theorem variation_expansion :
    Rapid (tail projectionError) ∧ ∀ m d : ℕ,
      |collision (d+m) * totalVariation m d - profile m| ≤ tail projectionError d :=
  ⟨local_expansion.1, profile_estimate verified_mixing moments⟩

theorem variation_overlap :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m d : ℕ,
      |collision m - collision (d+m)*totalVariation m d - shared m| ≤ K :=
  uniform_comparison verified_mixing moments

theorem logarithmic_deficit :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      lowRate * Real.log m - K ≤ (m:ℝ) - (d+m:ℕ) * totalVariation m d ∧
      (m:ℝ) - (d+m:ℕ) * totalVariation m d ≤ highRate * Real.log m + K :=
  deficit_explicit verified_mixing moments

theorem projection_law :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      a * Real.log m / n ≤ (m:ℝ) / n - totalVariation m (n-m) ∧
      (m:ℝ) / n - totalVariation m (n-m) ≤ b * Real.log m / n :=
  Energy.projection_law verified_mixing moments

theorem overlap_control :
    ∃ q K : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ K ∧ ∀ H : ℝ, 0 ≤ H → ∀ m : ℕ,
      0 ≤ overlapLimit H - overlap H m ∧
      overlapLimit H - overlap H m ≤ K * Real.sqrt H * q^m :=
  overlap_stabilizes moments

theorem projection_expansion :
    LogRapid (fun m d => collision (d+m)*totalVariation m d -
      (collision m - overlapLimit (collision m))) ∧
    LogRapid (fun m d => slope * ((m:ℝ) - (d+m:ℕ)*totalVariation m d) -
      overlapLimit (collision m) + intercept * (1 - (m:ℝ)/(d+m:ℕ))) :=
  ⟨refined_variation verified_mixing moments, normalized_variation verified_mixing moments⟩

theorem overlap_rates {L R s : ℝ} (hL : 4/3 < L) (hR : 1 < R)
    (hs : 1/2 ≤ s) (hu : s ≤ 1) (hr : R^s * Overlap.rate s < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ H : ℝ in atTop,
      slope * (Real.log H / Real.log L) - B ≤ overlapLimit H ∧
      overlapLimit H ≤ slope * (Real.log H / Real.log R) + B :=
  Overlap.overlap_rates verified_mixing moments hL hR hs hu hr

theorem deficit_rates {L R s : ℝ} (hL : 4/3 < L) (hR : 1 < R)
    (hs : 1/2 ≤ s) (hu : s ≤ 1) (hr : R^s * Overlap.rate s < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      Real.log m / Real.log L - B ≤ (m:ℝ) - (d+m:ℕ)*totalVariation m d ∧
      (m:ℝ) - (d+m:ℕ)*totalVariation m d ≤ Real.log m / Real.log R + B :=
  Overlap.deficit_rates verified_mixing moments hL hR hs hu hr

theorem projection_limits {m n : ℕ → ℕ}
    (hd : Tendsto m atTop atTop) (hle : ∀ i, m i ≤ n i) {x : ℝ}
    (hx : Tendsto (fun i => ((m i:ℝ) - (n i:ℝ)*totalVariation (m i) (n i - m i)) /
      Real.log (m i)) atTop (𝓝 x)) :
    1 / Real.log (4/3) ≤ x ∧ x < 127/10 :=
  Overlap.limit_point verified_mixing moments hd hle hx

/-! The threshold and upper bound are unconditional. The lower estimate
uses the indicated density, and the limit uses an approaching sequence. -/

theorem entropy_threshold :
    (∃! t : ℝ, Entropy.Critical t) ∧
    ∀ t, Entropy.Critical t →
      t ∈ Set.Ioo (6090897679/10^10:ℝ) (6090897680/10^10) ∧
      Entropy.divergence t = Real.log 4 / t - 2*Real.log 3 ∧
      12692714/10^6 < 1 / Entropy.divergence t ∧ 1 / Entropy.divergence t < 12692715/10^6 :=
  ⟨Entropy.critical_unique, fun _ h =>
    ⟨Entropy.critical_bracket h,Entropy.critical_value h,Entropy.critical_cost h⟩⟩

theorem entropy_upper {t b : ℝ} (h : Entropy.Critical t)
    (hb : 0 < b) (hd : b < Entropy.divergence t) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, overlapLimit H ≤ slope*(Real.log H/b)+B) ∧
    (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      (m:ℝ) - (d+m:ℕ)*totalVariation m d ≤ Real.log m / b + B) :=
  Entropy.upper verified_mixing moments h hb hd

theorem entropy_lower {θ b : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) (3/4))
    (hf : Entropy.HasDensity θ) (hb : Entropy.divergence θ < b) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, slope*(Real.log H/b)-B ≤ overlapLimit H) ∧
    (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      Real.log m / b - B ≤ (m:ℝ) - (d+m:ℕ)*totalVariation m d) :=
  Entropy.lower verified_mixing moments hθ hf hb

theorem entropy_limits {t : ℝ} (h : Entropy.Critical t) (hs : Entropy.FromBelow t) :
    Tendsto (fun H => overlapLimit H / Real.log H) atTop (𝓝 (slope / Entropy.divergence t)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      |((m:ℝ) - n*totalVariation m (n-m)) / Real.log m - 1 / Entropy.divergence t| < ε :=
  Entropy.limits verified_mixing moments h hs

theorem entropy_ceiling :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      ((m:ℝ) - n*totalVariation m (n-m)) / Real.log m < 12692715/10^6 := by
  obtain ⟨_,h⟩ := Entropy.critical_unique.exists
  exact Entropy.deficit_upper verified_mixing moments h (Entropy.critical_cost h).2

/-- The external input is restricted to the cylinder density at this one parameter. -/
theorem density_example (h : Entropy.HasDensity (110539/200000)) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      603949/100000 < ((m:ℝ) - n*totalVariation m (n-m)) / Real.log m :=
  Entropy.deficit_lower verified_mixing moments (by constructor <;> norm_num)
    h Entropy.example_cost.1

/-! The double logarithm is an unconditional improvement of the
upper bound. None of these estimates assumes a density theorem. -/

theorem tilted_cutoff {t : ℝ} (h : Entropy.Critical t) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (z : ℝ), 0 ≤ z →
      rowMean k (fun v => min 1 (Front.scaleAt t k * Real.exp (-Real.log 4*z) * tilt k v)) ≤
        B*(1+z)*Real.exp (-Front.speed t*z) :=
  Front.cutoff h

theorem tilted_moments {t p : ℝ} (h : Entropy.Critical t) (hp : 0 < p)
    (hu : p < Front.exponent t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      Front.scaleAt t k ^ p * rowMean k (fun v => tilt k v ^ p) ≤ C :=
  Front.moment_bound h hp hu

theorem logarithmic_upper {t : ℝ} (h : Entropy.Critical t) :
    (∃ C : ℝ, ∀ H : ℝ, 1 < H → overlapLimit H ≤ slope * Front.center t H + C) ∧
    (∃ C : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (m:ℝ) - n*totalVariation m (n-m) ≤ Front.center t m + C) :=
  ⟨Front.sharp_overlap verified_mixing moments h,Front.sharp_deficit verified_mixing moments h⟩

theorem critical_law :
    0 < kappa ∧ Tendsto (fun t : ℝ => t^2 * Adic.upper t) atTop (𝓝 kappa) ∧
    Tendsto (fun t => Adic.clipped t - 2*kappa*Real.log t) atTop (𝓝 finitePart) ∧
    Tendsto (fun t => Adic.hard t - 2*kappa*Real.log t) atTop (𝓝 (finitePart-kappa)) :=
  ⟨(critical_tail verified_mixing).1, Adic.haar_tail verified_mixing,
    Adic.clipped_limit verified_mixing, Adic.hard_limit verified_mixing⟩

theorem edge_laws :
    Edge.Vanishes (fun n x => excess n x - Edge.profile Edge.base n x) ∧
    Edge.Vanishes (fun n x => Edge.strict n x - kappa * Gaussian.upper (Edge.coord n x)) ∧
    Edge.Vanishes (fun n x => above n x - Edge.profile Edge.edgeConstant n x) :=
  ⟨Edge.excess_profile verified_mixing, Edge.moving_tail verified_mixing,
    Edge.strict_profile verified_mixing⟩

theorem kolmogorov_law :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ) * logDistance n) atTop
      (𝓝 (sigma / (drift * Real.sqrt (2*Real.pi)))) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (logDistance n - Edge.firstConstant/Real.sqrt (n:ℝ))) atTop
      (𝓝 ((intercept - (finitePart-kappa))/(2*slope))) := by
  constructor
  · apply (Edge.sharp_first verified_mixing).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_distance_eq hn]
  · rw [show intercept - (finitePart-kappa) = Edge.edgeConstant by
      rw [Edge.edgeConstant, Edge.base]; ring]
    apply (Edge.sharp_second verified_mixing).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_distance_eq hn]

theorem increment_center :
    (∃ e : ℕ → ℝ, Rapid e ∧ ∀ p : ℕ → Row, Increment.Family p →
      Summable (Increment.change p) ∧
      ∀ m, |Increment.shiftAt p m - Increment.shift p| ≤ e m) ∧
    Rapid (fun d => Increment.shift (Increment.weight d) - Increment.shift tilt) :=
  ⟨Increment.stabilized verified_mixing moments, Increment.shift_limit verified_mixing moments⟩

theorem increment_smoothing :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ → Row, Increment.Family p →
      ∀ m M : ℕ, 0 < m → 2*m ≤ M → ∀ w : ℝ,
        |Increment.smoothTail p m M w - Increment.expansion (Increment.shift p) m M w| ≤ C/m :=
  Increment.smooth_expansion verified_mixing moments

open Increment (Family weight waveTail tiltedTail)
open Increment.Grid (limitPeak peak jump floorConstant)

theorem lattice_constant :
    (∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → Summable (jump p) ∧
      ∀ k, |peak p k - limitPeak p| ≤ e k) ∧
    Rapid (fun d => limitPeak (weight d) - limitPeak tilt) ∧
    0 < floorConstant ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → floorConstant ≤ limitPeak p ∧ limitPeak p ≤ C :=
  ⟨Increment.Grid.peak_stabilizes verified_mixing moments,
    Increment.Grid.peak_limit verified_mixing moments, Increment.Grid.floor_pos,
    Increment.Grid.peak_bounds verified_mixing moments⟩

theorem increment_gaussian :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      |Increment.Grid.distance m (tiltedTail m) - limitPeak tilt / Real.sqrt (m:ℝ)| ≤
        C/m ∧
      ∀ d : ℕ, |Increment.Grid.distance m (waveTail d m) -
        limitPeak (weight d) / Real.sqrt (m:ℝ)| ≤ C/m := by
  obtain ⟨K,hK⟩ := Increment.uniform verified_mixing moments
  obtain ⟨C,hC,h⟩ := Increment.Grid.sharp_rate verified_mixing moments
  refine ⟨C,hC,fun m hm => ⟨?_,fun d => ?_⟩⟩
  · rw [← Increment.Grid.height_tilt]
    exact h tilt (.inl rfl) m hm
  rw [← Increment.Grid.height_wave hK]
  exact h (weight d) (.inr ⟨d,rfl⟩) m hm

open Increment (shift shiftAt)
open Increment.Grid (directed sidePeak sideLimit sideJump extremum crest fromLeft fromRight)
open Gaussian (pdf)

theorem increment_sides :
    (∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 →
      Summable (sideJump p s) ∧ ∀ k, |sidePeak p k s - sideLimit p s| ≤ e k) ∧
    (∀ s : ℝ, |s| = 1 → Rapid (fun d => sideLimit (weight d) s - sideLimit tilt s)) ∧
    (∀ p, Family p → limitPeak p = max (sideLimit p 1) (sideLimit p (-1))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| = 1 → ∀ m : ℕ, 0 < m →
      |directed m (tiltedTail m) s - sideLimit tilt s / Real.sqrt (m:ℝ)| ≤ C/m ∧
      ∀ d : ℕ, |directed m (waveTail d m) s -
        sideLimit (weight d) s / Real.sqrt (m:ℝ)| ≤ C/m := by
  obtain ⟨K,hK⟩ := Increment.uniform verified_mixing moments
  obtain ⟨C,hC,h⟩ := Increment.Grid.directed_rate verified_mixing moments
  refine ⟨Increment.Grid.side_stabilizes verified_mixing moments,
    fun _ hs => Increment.Grid.side_limit verified_mixing moments hs,
    fun _ hp => Increment.Grid.limit_max verified_mixing moments hp,
    C,hC,fun s hs m hm => ⟨?_,fun d => ?_⟩⟩
  · rw [← Increment.Grid.height_tilt]
    exact h tilt (.inl rfl) s hs m hm
  rw [← Increment.Grid.height_wave hK]
  exact h (weight d) (.inr ⟨d,rfl⟩) s hs m hm

theorem increment_coefficients {p : ℕ → Row} (hp : Family p) (k : ℕ) :
    ∃ i < 3^k, ∃ j < 3^k, 0 < p k i ∧ 0 < p k j ∧
      (∀ v < 3^k, fromLeft p k v ≤ fromLeft p k i ∧ fromRight p k j ≤ fromRight p k v) ∧
      extremum p k 1 = fromLeft p k i ∧ -extremum p k (-1) = fromRight p k j ∧
      sidePeak p k 1 = pdf 0 * max 0 (fromLeft p k i-1/3) ∧
      sidePeak p k (-1) = pdf 0 * crest (1/3-fromRight p k j) ∧
      peak p k = Increment.Grid.evaluate (fromLeft p k i) (fromRight p k j) :=
  Increment.Grid.finite_evaluation hp k

theorem increment_sign {p : ℕ → Row} (hp : Family p) :
    pdf 0 * (shift p+5/12) ≤ sideLimit p 1 ∧
    (1/12 < shift p → sideLimit p (-1) ≤ pdf 0 * (1/2) ∧
      sideLimit p (-1) < sideLimit p 1 ∧ limitPeak p = sideLimit p 1) :=
  ⟨Increment.Grid.plus_limit_bound verified_mixing moments hp,fun h =>
    ⟨Increment.Grid.minus_limit_bound verified_mixing moments hp h,
      Increment.Grid.positive_limit verified_mixing moments hp h⟩⟩

theorem tilted_shift :
    Monotone (shiftAt tilt) ∧ 4/5 < shift tilt ∧
    (∀ᶠ d in atTop, 4/5 < shift (weight d)) ∧ pdf 0 * (73/60) < sideLimit tilt 1 :=
  ⟨Increment.Grid.tilt_mono, Increment.Grid.tilt_shift verified_mixing moments,
    Increment.Grid.shift_eventual verified_mixing moments,
    Increment.Grid.tilt_peak verified_mixing moments⟩

theorem increment_direction {a : ℝ} (ha : 1/12 < a) :
    ∀ᶠ m : ℕ in atTop,
      (a ≤ shift tilt → directed m (tiltedTail m) (-1) < directed m (tiltedTail m) 1) ∧
      ∀ d : ℕ, a ≤ shift (weight d) →
        directed m (waveTail d m) (-1) < directed m (waveTail d m) 1 := by
  obtain ⟨K,hK⟩ := Increment.uniform verified_mixing moments
  filter_upwards [Increment.Grid.positive_uniform verified_mixing moments ha] with m h
  constructor
  · rw [← Increment.Grid.height_tilt]
    exact h tilt (.inl rfl)
  intro d
  rw [← Increment.Grid.height_wave hK]
  exact h (weight d) (.inr ⟨d,rfl⟩)

end
end Energy.Results
