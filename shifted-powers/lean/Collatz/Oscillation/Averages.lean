module

public import Collatz.Oscillation.Uniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

abbrev uniformLaw := volume.restrict (Set.Ico (0:ℝ) 1)

instance uniform_prob : IsProbabilityMeasure uniformLaw := by
  constructor
  simp [uniformLaw,Real.volume_Ico]

def Averaged (f : ℝ → ℝ) :=
  Tendsto (avg (fun i => f (tau i))) atTop (𝓝 (∫ x, f x ∂uniformLaw))

lemma averaged_cell (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (c : ℝ) :
    Averaged ((Set.Ico a b).indicator (fun _ => c)) := by
  have hsub : Set.Ico a b ⊆ Set.Ico (0:ℝ) 1 := Set.Ico_subset_Ico ha hb
  rw [Averaged,integral_indicator measurableSet_Ico,uniformLaw,
    Measure.restrict_restrict_of_subset hsub,setIntegral_const,Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  apply ((uniform_Ico ha hb hab).mul_const c).congr
  intro N
  rw [avg,avg,div_mul_eq_mul_div,sum_mul]
  apply congrArg (· / (N:ℝ))
  apply sum_congr rfl
  intro i _
  simp [Set.indicator,ite_mul]

def bin (N i : ℕ) := Set.Ico ((i:ℝ)/(N+1)) (((i:ℝ)+1)/(N+1))

def tiled (N : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range (N+1), (bin N i).indicator (fun _ => f i) x

lemma tile_integrable (N i : ℕ) (f : ℕ → ℝ) :
    Integrable ((bin N i).indicator (fun _ => f i)) uniformLaw :=
  (integrable_const _).indicator measurableSet_Ico

lemma tiled_integrable (N : ℕ) (f : ℕ → ℝ) : Integrable (tiled N f) uniformLaw :=
  integrable_finsetSum _ fun i _ => tile_integrable N i f

theorem tiled_avg (N : ℕ) (f : ℕ → ℝ) : Averaged (tiled N f) := by
  have hx (i : ℕ) (hi : i ∈ range (N+1)) :
      Averaged ((bin N i).indicator (fun _ => f i)) := by
    have hi' : (i:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    apply averaged_cell (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  unfold Averaged at *
  unfold tiled
  rw [integral_finsetSum _ (fun i _ => tile_integrable N i f)]
  apply (tendsto_finsetSum _ hx).congr
  intro M
  simp only [avg,← sum_div]
  rw [sum_comm]

def location (N : ℕ) (x : ℝ) := ⌊x*(N+1:ℝ)⌋₊

lemma bin_iff (N i : ℕ) (hx : 0 ≤ x) :
    x ∈ bin N i ↔ location N x = i := by
  rw [bin,Set.mem_Ico,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity),
    location,Nat.floor_eq_iff (by positivity)]

lemma location_lt (N : ℕ) (hx : x ∈ Set.Ico (0:ℝ) 1) : location N x < N+1 := by
  have hp := hx.1
  rw [location,Nat.floor_lt (by positivity),Nat.cast_add,Nat.cast_one]
  exact mul_lt_of_lt_one_left (by positivity) hx.2

lemma tiled_value (N : ℕ) (f : ℕ → ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    tiled N f x = f (location N x) := by
  rw [tiled,sum_eq_single_of_mem (location N x) (mem_range.mpr (location_lt N hx)),
    Set.indicator_of_mem ((bin_iff _ _ hx.1).mpr rfl)]
  intro i _ hi
  exact Set.indicator_of_notMem (fun h => hi ((bin_iff _ _ hx.1).mp h).symm) _

lemma bin_sub {N i : ℕ} (hi : i < N+1) : bin N i ⊆ Set.Ico (0:ℝ) 1 := by
  have hi' : (i:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hi
  exact Set.Ico_subset_Ico (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

lemma bin_dist {N i : ℕ} (hx : x ∈ bin N i) (hy : y ∈ bin N i) :
    dist y x < 1/((N:ℝ)+1) := by
  have h : ((i:ℝ)+1)/(N+1) = (i:ℝ)/(N+1) + 1/(N+1:ℝ) := add_div _ _ _
  rw [Real.dist_eq,abs_lt]
  unfold bin at hx hy
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

def envelope (f : ℝ → ℝ) (N : ℕ) :=
  tiled N (fun i => sSup (f '' bin N i))

variable {f : ℝ → ℝ} {M : ℝ}

lemma envelope_bounds (h : ∀ x ∈ Set.Ico (0:ℝ) 1, |f x| ≤ M)
    (hx : x ∈ Set.Ico (0:ℝ) 1) (N : ℕ) :
    f x ≤ envelope f N x ∧ ‖envelope f N x‖ ≤ M := by
  rw [envelope,tiled_value _ _ hx]
  have hs : f x ∈ f '' bin N (location N x) := Set.mem_image_of_mem _ ((bin_iff _ _ hx.1).mpr rfl)
  have hu : ∀ b ∈ f '' bin N (location N x), b ≤ M := by
    rintro _ ⟨y,hy,rfl⟩
    exact (le_abs_self _).trans (h _ (bin_sub (location_lt N hx) hy))
  have hle := le_csSup ⟨M,hu⟩ hs
  exact ⟨hle,by rw [Real.norm_eq_abs,abs_le]; exact
    ⟨(abs_le.mp (h x hx)).1.trans hle,csSup_le ⟨_,hs⟩ hu⟩⟩

lemma envelope_limit (h : ∀ x ∈ Set.Ico (0:ℝ) 1, |f x| ≤ M) (hc : ContinuousAt f x)
    (hx : x ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun N => envelope f N x) atTop (𝓝 (f x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N =>
    ha.trans_le (envelope_bounds h hx N).1,?_⟩
  intro b hb
  obtain ⟨b',hb',hle⟩ := exists_between hb
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp hc _ (sub_pos.mpr hb')
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)]
    with N hN
  rw [envelope,tiled_value _ _ hx]
  have hn := (bin_iff N _ hx.1).mpr (rfl : location N x = _)
  refine lt_of_le_of_lt (csSup_le ⟨f x,Set.mem_image_of_mem _ hn⟩ ?_) hle
  rintro _ ⟨y,hy,rfl⟩
  have hh := hg ((bin_dist hn hy).trans hN)
  rw [Real.dist_eq,abs_lt] at hh
  linarith

theorem envelope_integral (h : ∀ x ∈ Set.Ico (0:ℝ) 1, |f x| ≤ M)
    (hc : ∀ᵐ x ∂uniformLaw, ContinuousAt f x) :
    Tendsto (fun N => ∫ x, envelope f N x ∂uniformLaw)
      atTop (𝓝 (∫ x, f x ∂uniformLaw)) := by
  have hm : ∀ᵐ x ∂uniformLaw, x ∈ Set.Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · exact fun N => (tiled_integrable _ _).aestronglyMeasurable
  · exact integrable_const _
  · exact fun N => hm.mono fun _ hx => (envelope_bounds h hx N).2
  filter_upwards [hm,hc] with x hx hh
  exact envelope_limit h hh hx

lemma averaged_upper (h : ∀ x ∈ Set.Ico (0:ℝ) 1, |f x| ≤ M)
    (hc : ∀ᵐ x ∂uniformLaw, ContinuousAt f x) (hb : (∫ x, f x ∂uniformLaw) < b) :
    ∀ᶠ N in atTop, avg (fun i => f (tau i)) N < b := by
  obtain ⟨k,hk⟩ := ((envelope_integral h hc).eventually (Iio_mem_nhds hb)).exists
  have hh : Averaged (envelope f k) := tiled_avg _ _
  unfold Averaged at hh
  filter_upwards [hh.eventually (Iio_mem_nhds hk)] with N hN
  apply lt_of_le_of_lt _ hN
  exact avg_mono _ _ (fun i => (envelope_bounds h (Set.Ioo_subset_Ico_self (tau_mem i)) k).1) _

/-- Equidistribution for all bounded tests continuous almost everywhere.
    The test need not be continuous at any one of the sampled phases. -/
theorem averaged (h : ∀ x ∈ Set.Ico (0:ℝ) 1, |f x| ≤ M)
    (hc : ∀ᵐ x ∂uniformLaw, ContinuousAt f x) : Averaged f := by
  rw [Averaged,tendsto_order]
  refine ⟨?_,fun _ => averaged_upper h hc⟩
  intro a ha
  have hn := averaged_upper (f := fun x => -f x)
    (M := M) (fun x hx => by simpa using h x hx) (hc.mono fun _ hx => hx.neg)
    (b := -a) (by rwa [integral_neg,neg_lt_neg_iff])
  simpa only [avg,sum_neg_distrib,neg_div,neg_lt_neg_iff] using hn

end

end Collatz.Oscillation
