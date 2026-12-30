module

public import Energy.Projection.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Uniform reduction of the projected separation to the full-depth problem. -/

namespace Energy
open Filter Topology Finset
noncomputable section

/-- Half the total variation norm after removing a multiple of the tilted law.
The row f is allowed to have either sign. -/
def centered (m : ℕ) (f : Row) :=
  gap m f (fun v => rowMean m f * tilt m v) / 2

def totalVariation (m d : ℕ) :=
  gap m (fun v => observed m d v / collision (d+m)) (tilt m) / 2

def profile (m : ℕ) := centered m (localConstant m)

theorem centered_bound (m : ℕ) (f g : Row) :
    |centered m f - centered m g| ≤ gap m f g := by
  let a := fun v => rowMean m f * tilt m v
  let b := fun v => rowMean m g * tilt m v
  have h : gap m a b ≤ gap m f g := by
    rw [gap_scale]
    exact gap_mean m _ _
  change |gap m f a / 2 - gap m g b / 2| ≤ gap m f g
  have s := gap_symm m a b
  have t := gap_symm m f g
  rw [abs_le]
  constructor <;> linarith [gap_tri m f g a, gap_tri m g b a,
    gap_tri m g f b, gap_tri m f a b]

lemma centered_add (m : ℕ) (f : Row) (c : ℝ) :
    centered m (fun v => c * tilt m v + f v) = centered m f := by
  unfold centered
  rw [mean_add, mean_mul, tilt_mean, mul_one]
  apply congrArg (· / 2)
  apply congrArg (rowMean m)
  funext v
  dsimp only
  congr 1
  ring

lemma centered_density (m : ℕ) :
    centered m (densitySq m) = collision m - shared m := by
  have he (v : ℕ) : |densitySq m v - collision m * tilt m v| =
      densitySq m v + collision m * tilt m v -
      2*min (densitySq m v) (collision m * tilt m v) := by
    rcases le_total (densitySq m v) (collision m * tilt m v) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  change (rowMean m (fun v => |densitySq m v - collision m * tilt m v|))/2 = _
  simp only [he]
  rw [mean_sub, mean_add, mean_mul, mean_mul, tilt_mean,
    show rowMean m (densitySq m) = collision m from rfl, shared]
  ring

theorem variation_mass (m d : ℕ) :
    collision (d+m) * totalVariation m d = centered m (observed m d) := by
  have h := zero_lt_one.trans_le (collision_one_le (d+m))
  have he (v : ℕ) :
      |observed m d v / collision (d+m) - tilt m v| =
      (1/collision (d+m)) * |observed m d v - collision (d+m) * tilt m v| := by
    rw [← abs_of_pos (one_div_pos.mpr h), ← abs_mul]
    congr 1
    field_simp
  unfold centered totalVariation gap
  rw [observed_mean]
  simp only [he]
  rw [mean_mul]
  field_simp

theorem profile_estimate (hm : Mixing) (hp : PairMoment) (m d : ℕ) :
    |collision (d+m) * totalVariation m d - profile m| ≤ tail projectionError d := by
  have h := (centered_bound _ _ _).trans (local_expansion hm hp m d)
  unfold linearRow at h
  rw [centered_add] at h
  rwa [variation_mass]

theorem profile_shared (hm : Mixing) (hp : PairMoment) (m : ℕ) :
    |profile m - (collision m - shared m)| ≤ tail projectionError 0 := by
  rw [← centered_density]
  exact (centered_bound _ _ _).trans (local_constant_bound hm hp m)

/-- For each depth m the leading profile is independent of the excess depth d.
In particular, replacing the excess depth by zero costs O(1) in unnormalized mass. -/
theorem uniform_comparison (hm : Mixing) (hp : PairMoment) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m d : ℕ,
      |collision m - collision (d+m)*totalVariation m d - shared m| ≤ K := by
  have h := (projection_rapid hm hp).absoluteTail
  obtain ⟨A,hA,ha⟩ := h 0
  refine ⟨A + tail projectionError 0, add_nonneg hA (tail_nonneg _ _), fun m d => ?_⟩
  have hv : tail projectionError d ≤ A := by
    simpa only [pow_zero, mul_one, abs_of_nonneg (tail_nonneg _ _)] using ha d
  rw [show collision m - collision (d+m)*totalVariation m d - shared m =
    - (collision (d+m)*totalVariation m d - (collision m - shared m)) by ring, abs_neg]
  exact (abs_sub_le _ (profile m) _).trans (add_le_add
    ((profile_estimate hm hp m d).trans hv) (profile_shared hm hp m))

end
end Energy

/-! The logarithmic deficit, uniformly over all larger collision depths. -/

namespace Energy
open Real Filter Topology
noncomputable section

lemma variation_nonneg (m d : ℕ) : 0 ≤ totalVariation m d :=
  div_nonneg (gap_nn _ _ _) (by norm_num)

lemma variation_le_one (m d : ℕ) : totalVariation m d ≤ 1 := by
  have hp := zero_lt_one.trans_le (collision_one_le (d+m))
  apply le_of_mul_le_mul_left _ hp
  rw [variation_mass, mul_one, centered, div_le_iff₀ (by norm_num : (0:ℝ)<2), gap,
    observed_mean]
  have e (v : ℕ) : |observed m d v - collision (d+m)*tilt m v| ≤
      observed m d v + collision (d+m)*tilt m v := by
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (observed_nonneg _ _ _),
          abs_of_nonneg (mul_nonneg hp.le (tilt_nonneg _ _))])
  apply (mean_le m e).trans
  rw [mean_add, mean_mul, tilt_mean, observed_mean]
  linarith

theorem scalar_uniform (hm : Mixing) (hp : PairMoment) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |collision n - slope*n| ≤ B := by
  obtain ⟨A,hA,h⟩ := energy_rapid hm hp 0
  refine ⟨A + |intercept|,by positivity, fun n => ?_⟩
  have he := h n
  rw [pow_zero, mul_one] at he
  simpa only [sub_add_cancel, sub_add_eq_sub_sub] using
    (abs_add_le (collision n - (slope*n + intercept)) intercept).trans
      (add_le_add he le_rfl)

lemma comparison_scaled (hm : Mixing) (hp : PairMoment) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m d : ℕ,
      |slope*((m:ℝ) - (d+m:ℕ)*totalVariation m d) - shared m| ≤ K := by
  obtain ⟨A,hA,ha⟩ := uniform_comparison hm hp
  obtain ⟨B,hB,hb⟩ := scalar_uniform hm hp
  refine ⟨A+2*B,by positivity,fun m d => ?_⟩
  have h := (abs_le.mp (ha m d))
  have t := abs_le.mp (hb m)
  have e : |(collision (d+m) - slope*(d+m:ℕ)) * totalVariation m d| ≤ B := by
    rw [abs_mul, abs_of_nonneg (variation_nonneg _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (variation_le_one _ _)).trans (hb _)
  rw [abs_le] at e ⊢
  constructor <;> linarith

lemma density_max (m : ℕ) : collision m ≤ (256:ℝ)^m := by
  have h := mean_le m (tilt_domination m)
  rw [mean_mul, tilt_mean, mul_one] at h
  exact h

lemma shared_small (m : ℕ) : shared m ≤ collision m :=
  mean_le m fun _ => min_le_left _ _

def lowRate : ℝ := 1 / log 256
def highRate : ℝ := 2 / log (100/99)

lemma low_pos : 0 < lowRate := one_div_pos.mpr (log_pos (by norm_num))
lemma high_pos : 0 < highRate := div_pos (by norm_num) (log_pos (by norm_num))

lemma lower_choice (m : ℕ) :
    ∃ t : ℕ, (lowRate*log (collision m) - 1 ≤ t) ∧ collision t ≤ shared m := by
  let a := log (collision m) / log 256
  have h1 := collision_one_le m
  have hl : 0 < log 256 := log_pos (by norm_num)
  have hn : 0 ≤ a := div_nonneg (log_nonneg h1) hl.le
  let t := ⌊a⌋₊
  have ht : (t:ℝ) ≤ a := Nat.floor_le hn
  have e : (256:ℝ)^t ≤ collision m := by
    apply (log_le_log_iff (by positivity) (zero_lt_one.trans_le h1)).mp
    rw [log_pow]
    exact (le_div_iff₀ hl).mp ht
  have he : t ≤ m := by
    refine le_of_not_gt fun h => ?_
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 256) h).not_ge
      (e.trans (density_max m))
  refine ⟨t,?_,?_⟩
  · have hw : a < t+1 := Nat.lt_floor_add_one a
    rw [show lowRate*log (collision m) = a by unfold lowRate a; ring]
    linarith
  have hb := shared_lower t (m-t) (by rwa [Nat.add_sub_of_le he])
  rwa [Nat.add_sub_of_le he] at hb

lemma upper_choice (m : ℕ) :
    ∃ t : ℕ, (t:ℝ) ≤ highRate*log (collision m)+1 ∧
      (t ≤ m → shared m ≤ collision m - collision (m-t) + 4) := by
  let a := 2 * log (collision m) / log (100/99)
  have hc := collision_one_le m
  have hp := zero_lt_one.trans_le hc
  have hl : 0 < log (100/99) := log_pos (by norm_num)
  have hn : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) (log_nonneg hc)) hl.le
  let t := ⌈a⌉₊
  have ht : a ≤ (t:ℝ) := Nat.le_ceil a
  have he : collision m ^ 2 * (99/100:ℝ)^t ≤ 1 := by
    rw [show (99/100:ℝ) = (100/99)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv,
      div_le_one (by positivity)]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow, Nat.cast_ofNat]
    exact (div_le_iff₀ hl).mp ht
  refine ⟨t,?_,fun h => ?_⟩
  · rw [show highRate*log (collision m) = a by unfold highRate a; ring]
    exact (Nat.ceil_lt_add_one hn).le
  have hroot : √(collision m) ≤ collision m := sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩
  have hprod : √(collision m) * collision (m-t) ≤ collision m ^ 2 := by
    rw [sq]
    exact mul_le_mul hroot (collision_strict.monotone (Nat.sub_le _ _))
      (zero_le_one.trans (collision_one_le _)) hp.le
  have hu := shared_upper t (m-t)
  rw [Nat.add_sub_of_le h] at hu
  have hs := (mul_le_mul_of_nonneg_right hprod (by positivity :
    0 ≤ (99/100:ℝ)^t)).trans he
  linarith

lemma shared_log_bounds (hm : Mixing) (hp : PairMoment) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      slope*(lowRate * log (collision m)) - B ≤ shared m ∧
      shared m ≤ slope*(highRate * log (collision m)) + B := by
  have hs := slope_pos hm hp
  obtain ⟨B,hB,hb⟩ := scalar_uniform hm hp
  refine ⟨slope + 2*B + 4,by positivity,fun m => ?_⟩
  constructor
  · obtain ⟨t,ht,h⟩ := lower_choice m
    linarith [abs_le.mp (hb t), mul_le_mul_of_nonneg_left ht hs.le]
  obtain ⟨t,ht,h⟩ := upper_choice m
  rcases le_total t m with hle|hle
  · have h0 := abs_le.mp (hb (m-t))
    rw [Nat.cast_sub hle] at h0
    linarith [h hle, abs_le.mp (hb m), mul_le_mul_of_nonneg_left ht hs.le]
  have e : (m:ℝ) ≤ t := by exact_mod_cast hle
  linarith [shared_small m, abs_le.mp (hb m),
    mul_le_mul_of_nonneg_left (e.trans ht) hs.le]

end
end Energy

/-! The observable discrepancy for two independent histories conditioned
on coincidence and a single history under the squared weights. -/

namespace Energy
open Real Filter Topology
noncomputable section

lemma log_comparison (hm : Mixing) (hp : PairMoment) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m : ℕ in atTop, |log (collision m) - log m| ≤ L := by
  have hs := slope_pos hm hp
  have h := ((energy_limit hm hp).log hs.ne').abs
  refine ⟨|log slope|+1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const (by linarith :
    |log slope| < |log slope|+1)] with m hm' hh
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm'
  rw [← log_div (zero_lt_one.trans_le (collision_one_le _)).ne' hm0.ne']
  exact hh.le

/-- Explicit coefficients for the logarithmic lower and upper estimates.
The excess depth d is arbitrary after the observation depth m is fixed. -/
theorem deficit_explicit (hm : Mixing) (hp : PairMoment) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      lowRate * log m - K ≤ (m:ℝ) - (d+m:ℕ) * totalVariation m d ∧
      (m:ℝ) - (d+m:ℕ) * totalVariation m d ≤ highRate * log m + K := by
  have hs := slope_pos hm hp
  obtain ⟨B,hB,hb⟩ := shared_log_bounds hm hp
  obtain ⟨C,hC,hc⟩ := comparison_scaled hm hp
  obtain ⟨L,hL,hl⟩ := log_comparison hm hp
  have ha := low_pos
  have hz := high_pos
  refine ⟨(B+C)/slope + (lowRate+highRate)*L,by positivity,?_⟩
  filter_upwards [hl] with m h
  intro d
  have h1 := abs_le.mp (hc m d)
  have h2 := abs_le.mp h
  have e : slope * ((B+C)/slope) = B+C := mul_div_cancel₀ _ hs.ne'
  have u := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2.1 ha.le) hs.le
  have w := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2.2 hz.le) hs.le
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith [(hb m).1, mul_nonneg hs.le (mul_nonneg hz.le hL)]
  apply le_of_mul_le_mul_left _ hs
  linarith [(hb m).2, mul_nonneg hs.le (mul_nonneg ha.le hL)]

/-- The signed deficit is of exact order (log m)/n for every n ≥ m. -/
theorem projection_law (hm : Mixing) (hp : PairMoment) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      a * log m / n ≤ (m:ℝ) / n - totalVariation m (n-m) ∧
      (m:ℝ) / n - totalVariation m (n-m) ≤ b * log m / n := by
  obtain ⟨K,_,h⟩ := deficit_explicit hm hp
  have hl := half_pos low_pos
  have hu := high_pos
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨lowRate/2, highRate*2, hl, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h,
    (ht.const_mul_atTop hl).eventually (eventually_ge_atTop K),
    (ht.const_mul_atTop hu).eventually (eventually_ge_atTop K)] with m hm' hh ha hb
  intro n hn
  have hn' : 0 < n := hm'.trans_le hn
  have hi := hh (n-m)
  rw [Nat.sub_add_cancel hn] at hi
  rw [div_sub' (by positivity : (n:ℝ) ≠ 0)]
  simp only [Function.comp_apply] at ha hb
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> linarith

end
end Energy
