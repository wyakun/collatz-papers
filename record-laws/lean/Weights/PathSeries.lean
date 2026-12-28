module

public import Weights.Boundary
public import Weights.Integer
public import Weights.Interfaces
public import Histories.First

/-! The inverse gains along a path. On a permanent integer orbit their
partial sums are an exponential transform of its forward energy. -/

@[expose] public section

namespace Collatz.Weights

open B2 Rates Histories Finset Function Real Filter MeasureTheory
open scoped ENNReal Topology Classical

noncomputable section

variable {z : Ω} {x n m k j r : ℕ} {c b : ℝ}

def finiteGainSum := address '' {z | z ∈ remains 0 ∧
  Summable (fun n : ℕ => exp (-X z n))}

lemma X_zero (z : Ω) : X z 0 = 0 := by
  have hs : stamp z 0 = 0 := by
    apply Nat.sInf_eq_zero.mpr
    right
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨⟨_,x,_,he,hl,_⟩,_⟩
    exact hl.ne he.symm
  simp [X,hs]

theorem rising_summable (hz : rising z) : Summable (fun n => exp (-X z n)) := by
  apply Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow (p := -2)).mpr (by norm_num))
  filter_upwards [hz.dominates 8 (by norm_num : (1:ℝ)/4 < 1/2),eventually_gt_atTop 0] with n hn hu
  have hp : 0 < (n:ℝ) := by exact_mod_cast hu
  rw [Real.norm_of_nonneg (exp_pos _).le,rpow_def_of_pos hp,exp_le_exp]
  linarith only [hn,Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/4)]

lemma eventual_gain (h : Summable (fun n => exp (-X z n))) :
    ∀ᶠ n in atTop, 0 ≤ X z n := by
  filter_upwards [h.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact neg_nonpos.mp (exp_le_one_iff.mp hn)

theorem finiteGain_sub : finiteGainSum ⊆ nearGain 0 := by
  rintro _ ⟨z,⟨hz,hs⟩,rfl⟩
  refine ⟨z,⟨hz,(eventual_gain hs).frequently.mono fun n hn => ?_⟩,rfl⟩
  simpa only [zero_mul,neg_zero,zero_sub] using (neg_nonpos.mpr (allowance_nn n)).trans hn

theorem finiteGain_size :
    dimH finiteGainSum = ENNReal.ofReal theta ∧
    Measure.hausdorffMeasure theta finiteGainSum = 0 := by
  obtain ⟨c,hc,hu,_⟩ := rising_dimension
  refine ⟨le_antisymm ((dimH_mono finiteGain_sub).trans_eq logarithmic_boundary.1) ?_,
    measure_mono_null finiteGain_sub logarithmic_boundary.2⟩
  rw [← hu]
  apply dimH_mono
  rintro _ ⟨z,⟨hz,hr⟩,rfl⟩
  exact ⟨z,⟨remains_zero hz hc.le,rising_summable hr⟩,rfl⟩

theorem integer_energy (hz : z ∈ remains 0) (ha : address z = x) (n : ℕ) :
    X z n = log (U^[n] x) - log x - Histories.cost n x := by
  rcases n with _|n
  · simp [X_zero]
  have hn := Nat.succ_pos n
  obtain ⟨h,hd⟩ := (address_hit ha hn).mp (stamp_hit hz le_rfl hn)
  rw [X,← hd,energy_clock h.1]
  ring

lemma energy_exp (hz : z ∈ remains 0) (ha : address z = x) (n : ℕ) :
    exp (-X z n) = x * exp (Histories.cost n x) / U^[n] x := by
  have hx := ((integer_tree x).mp ⟨z,hz,ha⟩).odd
  have hy := real_pos (odd_iter hx n)
  rw [integer_energy hz ha,show -(log (U^[n] x) - log x - Histories.cost n x) =
    log x + Histories.cost n x - log (U^[n] x) by ring,exp_sub,exp_add,exp_log hy,
    exp_log (real_pos hx)]

theorem gain_sum_identity (hz : z ∈ remains 0) (ha : address z = x) (n : ℕ) :
    ∑ j ∈ range n, exp (-X z j) = 3*x*(exp (Histories.cost n x) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := ((integer_tree x).mp ⟨z,hz,ha⟩).odd
    have hy := real_pos (odd_iter hx n)
    rw [sum_range_succ,ih,energy_exp hz ha,cost_succ,exp_add,Histories.toll,
      exp_log (by positivity)]
    field_simp
    ring

theorem integer_sum (hz : z ∈ remains 0) (ha : address z = x) (he : Escapes x) :
    HasSum (fun n => exp (-X z n)) (3*x*(exp (infinityCost x)-1)) := by
  have hx := ((integer_tree x).mp ⟨z,hz,ha⟩).odd
  have hs : Summable (fun n => exp (-X z n)) := by
    apply summable_of_sum_range_le (c:=3*x*(exp (infinityCost x)-1)) (fun n => (exp_pos _).le)
    intro n
    rw [gain_sum_identity hz ha]
    gcongr
    exact (cost_lt_infinity hx he n).le
  suffices h : ∑' n, exp (-X z n) = 3*x*(exp (infinityCost x)-1) from h ▸ hs.hasSum
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  simp_rw [gain_sum_identity hz ha]
  exact (((infinity_limit hx he).rexp.sub_const 1).const_mul (3*(x:ℝ)))

end
end Collatz.Weights
