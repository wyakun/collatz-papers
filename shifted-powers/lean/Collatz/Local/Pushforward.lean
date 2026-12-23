module

public import Collatz.Local.Haar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open MeasureTheory Measure TopologicalSpace ProbabilityTheory
open scoped ENNReal

def cylinders : Set (Set R) := {s | ∃ (n : ℕ) (a : R), s = cyl n a}

lemma cylinders_basis : IsTopologicalBasis cylinders := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨n,x,rfl⟩
    exact agree_open _ _
  intro a U ha hU
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨cyl n a,⟨n,a,rfl⟩,Agree.refl _ _,?_⟩
  intro x hx
  apply h
  rw [Metric.mem_ball,dist_eq_norm]
  exact lt_of_le_of_lt (agree_norm.mp hx) (by simpa using hn)

lemma cylinders_pi : IsPiSystem cylinders := by
  rintro _ ⟨n,x,rfl⟩ _ ⟨m,y,rfl⟩ ⟨z,hx,hy⟩
  rcases le_total n m with h|h
  · refine ⟨m,y,Set.inter_eq_self_of_subset_right ?_⟩
    intro a ha
    exact ((Agree.trans ha (Agree.symm hy)).mono h).trans hx
  refine ⟨n,x,Set.inter_eq_self_of_subset_left ?_⟩
  intro a ha
  exact ((Agree.trans ha (Agree.symm hx)).mono h).trans hy

lemma cyl_ne_zero (n : ℕ) (x : R) : uniform2 (cyl n x) ≠ 0 := by
  intro h
  have hh := cyl_mass n x
  rw [measureReal_def,h,ENNReal.toReal_zero] at hh
  exact (by positivity : (0:ℝ) < 1/2^n).ne hh

def uniformBall (n : ℕ) (x : R) := cond uniform2 (cyl n x)

instance (n : ℕ) (x : R) : IsProbabilityMeasure (uniformBall n x) :=
  cond_isProbabilityMeasure (cyl_ne_zero n x)

lemma uniformBall_real (n : ℕ) (x : R) {S : Set R} (hs : MeasurableSet S) :
    (uniformBall n x).real S =
      (∫ y in cyl n x, S.indicator (fun _ => (1:ℝ)) y ∂uniform2) /
        uniform2.real (cyl n x) := by
  rw [uniformBall,measureReal_def,cond_apply (cyl_meas ..),setIntegral_indicator hs,
    setIntegral_const,measureReal_def,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_inv]
  simp [div_eq_mul_inv,mul_comm]

/-- A uniform parameter on a chart maps to the uniform probability
    measure on the full output ball, as an equality of Borel measures. -/
theorem Zoom.pushforward {f : R[X]} {x : R} {n m : ℕ} (hz : Zoom f.eval x n m) :
    Measure.map f.eval (uniformBall n x) = uniformBall m (f.eval x) := by
  have hf : Measurable f.eval := f.continuous.measurable
  refine ext_of_generate_finite cylinders cylinders_basis.borel_eq_generateFrom cylinders_pi ?_ ?_
  · rintro S ⟨t,a,rfl⟩
    have hs := cyl_meas t a
    rw [Measure.map_apply hf hs]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [← measureReal_def,← measureReal_def,uniformBall_real n x (hf hs),uniformBall_real m _ hs]
    let F := (cyl t a).indicator (fun _ => (1:ℝ))
    have hr : Reads t F := by
      intro y z hy
      have he : y ∈ cyl t a ↔ z ∈ cyl t a :=
        ⟨fun h => hy.symm.trans h,fun h => hy.trans h⟩
      simp [F,Set.indicator,he]
    have he : (f.eval ⁻¹' cyl t a).indicator (fun _ => (1:ℝ)) = F ∘ f.eval := by
      funext y
      simp [Set.indicator,F]
    rw [he]
    exact hz.haar hr
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,measure_univ,measure_univ]

end

end Collatz.Local
