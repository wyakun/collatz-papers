import Energy.Adic.Series
import Energy.Distribution
import Energy.Projection.Deficit
import Mathlib.Probability.ConditionalProbability

/-!
# Two independent histories conditioned on a common residue

The conditional probability uses the event of equality at the full depth n.
The observable can use a smaller depth m. In particular logCDF and totalVariation
are evaluated under this experiment.
-/

namespace Energy.Adic
open scoped ENNReal
open PadicInt MeasureTheory Finset TaoCollatz Height
noncomputable section

def copies : Measure (Stream × Stream) := gaps.prod gaps

instance : IsProbabilityMeasure copies := by unfold copies; infer_instance

def observe (n : ℕ) (w : Stream) : ZMod (3^n) := toZModPow n (offset w)

def agree (n : ℕ) : Set (Stream × Stream) :=
  {w | observe n w.1 = observe n w.2}

def conditioned (n : ℕ) := ProbabilityTheory.cond copies (agree n)

def hit (n : ℕ) (S : Set ℕ) : Set (Stream × Stream) :=
  {w | value n (offset w.1) ∈ S}

lemma observe_measurable (n : ℕ) : Measurable (observe n) :=
  (measurable_reduction n).comp offset_continuous.measurable

def both (n : ℕ) (z : ZMod (3^n)) :=
  (observe n ⁻¹' {z}) ×ˢ (observe n ⁻¹' {z})

lemma both_measurable (n : ℕ) (z : ZMod (3^n)) : MeasurableSet (both n z) := by
  have h := observe_measurable n (measurableSet_singleton z)
  exact h.prod h

lemma atom (n : ℕ) (z : ZMod (3^n)) :
    gaps.real (observe n ⁻¹' {z}) = prob n z.val := by
  have h : gaps.map (observe n) = (syracZ n).toMeasure := by
    rw [← offset_law,Measure.map_map (measurable_reduction n) offset_continuous.measurable]
    rfl
  rw [measureReal_def,← Measure.map_apply (observe_measurable _) (measurableSet_singleton _),
    h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),prob_syracZ]

lemma both_mass (n : ℕ) (z : ZMod (3^n)) :
    copies.real (both n z) = (prob n z.val)^2 := by
  rw [copies,both,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,
    atom,sq]

lemma agree_measurable (n : ℕ) : MeasurableSet (agree n) := by
  have he : agree n = ⋃ z, both n z := by
    ext w
    simp only [agree,both,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_prod,Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,g⟩ => h.trans g.symm⟩
  rw [he]
  exact MeasurableSet.iUnion (both_measurable n)

lemma partition (n : ℕ) (S : Set ℕ) :
    copies.real (agree n ∩ hit n S) = rowMean n (S.indicator (densitySq n)) / 3^n := by
  classical
  let R (z : ZMod (3^n)) := if z.val ∈ S then both n z else ∅
  have h (z : ZMod (3^n)) (w : Stream × Stream) :
      w ∈ R z ↔ z.val ∈ S ∧ observe n w.1 = z ∧ observe n w.2 = z := by
    by_cases hz : z.val ∈ S <;> simp [R,hz,both]
  have hu : agree n ∩ hit n S = ⋃ z, R z := by
    ext w
    rw [Set.mem_inter_iff,Set.mem_iUnion]
    change (observe n w.1 = observe n w.2 ∧ (observe n w.1).val ∈ S) ↔ _
    simp only [h]
    exact ⟨fun ⟨he,hs⟩ => ⟨_,hs,rfl,he.symm⟩, fun ⟨_,hs,h₁,h₂⟩ =>
      ⟨h₁.trans h₂.symm,h₁.symm ▸ hs⟩⟩
  have hd : Pairwise (Function.onFun Disjoint R) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro w hx hy
    exact hxy (((h x w).mp hx).2.1.symm.trans ((h y w).mp hy).2.1)
  have hm : ∀ z, MeasurableSet (R z) := by
    intro z
    unfold R
    split
    · exact both_measurable _ _
    exact MeasurableSet.empty
  rw [hu,measureReal_iUnion_fintype hd hm,mean_residues,sum_div,sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z.val ∈ S
  · rw [Set.indicator_of_mem hz,show R z = both n z from ite_eq_left hz,both_mass,prob,
      densitySq,div_pow,sq ((3:ℝ)^n),div_div]
  simp [R,hz]

theorem agree_mass (n : ℕ) :
    copies.real (agree n) = collision n / 3^n := by
  simpa [hit] using! partition n Set.univ

theorem positive_agreement (n : ℕ) : 0 < copies.real (agree n) := by
  rw [agree_mass]
  exact div_pos (lt_of_lt_of_le zero_lt_one (collision_one_le n)) (by positivity)

theorem conditional_law (n : ℕ) (S : Set ℕ) :
    (conditioned n).real (hit n S) = rowMean n (S.indicator (densitySq n)) / collision n := by
  rw [conditioned,measureReal_def,ProbabilityTheory.cond_apply (agree_measurable n),
    ENNReal.toReal_mul, ENNReal.toReal_inv,← measureReal_def,← measureReal_def,agree_mass,
    partition,inv_mul_eq_div]
  have hc := lt_of_lt_of_le zero_lt_one (collision_one_le n)
  field_simp

theorem conditional_projection (m d v : ℕ) :
    (conditioned (d+m)).real (hit m {v%3^m}) =
      (observed m d v / collision (d+m)) / 3^m := by
  let S : Set ℕ := {i | i%3^m = v%3^m}
  have he : hit m {v%3^m} = hit (d+m) S := by
    ext w
    simp only [hit,S,Set.mem_ofPred_eq,Set.mem_singleton_iff,value_mod (Nat.le_add_left m d)]
  have hi : S.indicator (densitySq (d+m)) = slice m v (densitySq (d+m)) := by
    funext i
    by_cases h : i%3^m = v%3^m <;> simp [Set.indicator,slice,S,h]
  rw [he,conditional_law,hi,observed,coarse]
  have hc := lt_of_lt_of_le zero_lt_one (collision_one_le (d+m))
  field_simp

theorem conditional_cdf (n : ℕ) (t : ℝ) :
    (conditioned n).real {w | Real.log (layer n (offset w.1)) / n ≤ t} = logCDF n t := by
  let S : Set ℕ := {i | Real.log (rho n i) / n ≤ t}
  change (conditioned n).real (hit n S) = _
  rw [conditional_law,logCDF]
  congr 2

theorem conditional_tv (m d : ℕ) :
    (∑ z : ZMod (3^m), |(conditioned (d+m)).real (hit m {z.val}) -
      tilt m z.val / 3^m|) / 2 = totalVariation m d := by
  rw [totalVariation,gap,mean_residues]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  have h := conditional_projection m d z.val
  rw [Nat.mod_eq_of_lt z.val_lt] at h
  rw [h,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^m)]

end
end Energy.Adic
