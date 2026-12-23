module

public import Collatz.Oscillation.Support
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ε l r : ℝ} {s : Finset ℕ}

open scoped BoundedContinuousFunction

/-- At index N the sample consists of the first N+1 observations. -/
def samples (d N : ℕ) : Measure ℝ :=
  (((N+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i ∈ range (N+1), Measure.dirac (ratio d (i+1))

lemma samples_prob (d N : ℕ) : IsProbabilityMeasure (samples d N) := by
  constructor
  rw [samples,smul_apply,sum_apply]
  simp only [measure_univ,sum_const,card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

def empirical (d N : ℕ) : ProbabilityMeasure ℝ := ⟨samples d N,samples_prob d N⟩

lemma sample_avg (d N : ℕ) (g : ℝ → ℝ) :
    (∫ x, g x ∂samples d N) = avg (fun i => g (ratio d (i+1))) (N+1) := by
  rw [samples,integral_smul_measure,integral_finsetSum_measure (f := g)
    (μ := fun i => Measure.dirac (ratio d (i+1))) (fun _ _ => integrable_dirac (by finiteness))]
  simp [avg,integral_dirac,div_eq_inv_mul,ENNReal.toReal_add]

lemma test_limit (hd : 2 ≤ d) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun t => g (ratio d t) - g (curve d (phase t))) atTop (𝓝 0) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg.continuousOn (s := Set.Icc (-1) (ceiling d+1)))
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [(Metric.tendsto_nhds.mp (ratio_limit hd)) (min 1 δ)
    (lt_min one_pos hδ)] with t ht
  rw [Real.dist_eq,sub_zero,lt_min_iff] at ht
  have hp := curve_pos hd (phase t)
  have hl := (curve_bounds hd (phase t)).2
  obtain ⟨ha,hb⟩ := abs_lt.mp ht.1
  rw [Real.dist_eq,sub_zero,← Real.dist_eq]
  exact h _ ⟨by linarith,by linarith⟩ _ ⟨by linarith,by linarith⟩ (by rw [Real.dist_eq]; exact ht.2)

lemma avg_congr {f g : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun i => f i - g i) atTop (𝓝 0)) (hg : Tendsto (avg g) atTop (𝓝 a)) :
    Tendsto (avg f) atTop (𝓝 a) := by
  have he := h.cesaro.add hg
  rw [zero_add] at he
  unfold avg at he ⊢
  simpa only [sum_sub_distrib,div_eq_inv_mul,mul_sub,sub_add_cancel] using he

lemma avg_transfer {u : ℕ → ℝ} {f : ℝ → ℝ}
    (h : Tendsto (fun t => u t - f (phase t)) atTop (𝓝 0)) (hf : Averaged f) :
    Tendsto (avg (fun i => u (i+1))) atTop (𝓝 (∫ x, f x ∂uniformLaw)) :=
  avg_congr (h.comp (tendsto_add_atTop_nat 1)) hf

theorem ratio_tests (hd : 2 ≤ d) {g : ℝ → ℝ} {A : ℝ}
    (hg : Continuous g) (hA : ∀ x, |g x| ≤ A) :
    Tendsto (avg (fun i => g (ratio d (i+1)))) atTop (𝓝 (∫ x, g x ∂imageLaw d)) := by
  rw [imageLaw,integral_map (curve_mono hd).measurable.aemeasurable hg.aestronglyMeasurable]
  apply avg_transfer (f := fun x => g (curve d x)) (test_limit hd hg)
  exact averaged (fun _ _ => hA _) ((curve_ae hd).mono fun _ hx => hg.continuousAt.comp hx)

/-- Weak convergence of the empirical probability measures, without smoothing. -/
theorem empirical_limit (hd : 2 ≤ d) :
    Tendsto (empirical d) atTop (𝓝 (limitProb hd)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h := ratio_tests hd g.continuous (A := ‖g‖) (fun x => by
    rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x)
  exact (h.comp (tendsto_add_atTop_nat 1)).congr fun N => (sample_avg d N g).symm

theorem singular_continuous (hd : 2 ≤ d) :
    Tendsto (empirical d) atTop (𝓝 (limitProb hd)) ∧
    NullSingletonClass (imageLaw d) ∧ (imageLaw d).MutuallySingular volume ∧
    (imageLaw d).support = limits d :=
  ⟨empirical_limit hd,atomless hd,singular hd,support_eq hd⟩

lemma scaled_mean (hd : 2 ≤ d) :
    Tendsto (avg (fun i => scaled d (i+1))) atTop (𝓝 (∫ x, profile d x ∂uniformLaw)) :=
  avg_transfer (scaled_survival hd) (profile_averaged hd)

end

end Collatz.Oscillation
