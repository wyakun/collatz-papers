module

public import Weights.Cylinders
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A weak limit of finite conditional laws, tested only on clopen sets. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped ENNReal NNReal

variable {c l : ℝ} {n i : ℕ}

lemma cond_bound (hc : 0 < c) (hl : 0 < l)
    (h : ∀ᶠ n in atTop, l*(rt n)⁻¹ ≤ survive Rates.slope c n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, 0 < central.real (run n c) ∧
      ∀ i : ℕ, 2*i ≤ n → ∀ w : Bits i, (condition c n : Measure Ω).real (cyl w) ≤
        C * logCost (flow 0 w i) * wt Rates.slope w := by
  obtain ⟨D,hD,hb⟩ := continuation
  have hs := slope_bias.1
  refine ⟨2*D/(Rates.slope*l),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n he hn
  have h₁ := rt_pos n
  have h₀ : Rates.slope*(l*(rt n)⁻¹) ≤ central.real (run n c) := by
    rw [central,run_mass slope_bias hn hc.le]
    exact mul_le_mul_of_nonneg_left he hs.le
  have hp : 0 < central.real (run n c) := lt_of_lt_of_le (by positivity) h₀
  refine ⟨hp,?_⟩
  intro i hi w
  have hh := flow_nn (h := 0) le_rfl w i
  have hw := wt_pos slope_bias w
  have hx := logCost_pos hh
  have h₂ := rt_pos (n-i)
  have hr : (rt (n-i))⁻¹ ≤ 2*(rt n)⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ h₂ h₁,one_mul]
    exact (rt_mono (show n ≤ 2*(n-i) by omega)).trans (twice_rt _)
  rw [condition_apply hp,div_le_iff₀ hp]
  apply (run_extend hn (by omega : i ≤ n) w c).trans
  apply le_trans (mul_le_mul_of_nonneg_left (hb (n-i) _ hh) hw.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (by positivity))
  calc
    _ ≤ wt Rates.slope w * (D * logCost (flow 0 w i) * (2*(rt n)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (mul_pos hD hx).le) hw.le
    _ = _ := by field_simp

lemma clopen_limit {φ : ℕ → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}
    (ht : Tendsto φ atTop (𝓝 ν)) {s : Set Ω} (hs : IsClopen s) :
    Tendsto (fun n => (φ n : Measure Ω).real s) atTop (𝓝 ((ν : Measure Ω).real s)) :=
  NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto ht hs)

structure PathLaw (ν : Measure Ω) (c C : ℝ) : Prop where
  probability : IsProbabilityMeasure ν
  margin : 0 < c
  constant : 0 < C
  survives : ∀ᵐ z ∂ν, z ∈ remains c
  bound : ∀ {i : ℕ} (w : Bits i), ν.real (cyl w) ≤ C * logCost (flow 0 w i) * wt Rates.slope w

theorem path_measure : ∃ (ν : Measure Ω) (c C : ℝ), PathLaw ν c C := by
  obtain ⟨c,l,hc,hl,he⟩ := center_lower
  obtain ⟨C,hC,hu⟩ := cond_bound hc hl he
  obtain ⟨ν,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (condition c)
  refine ⟨ν,c,C,inferInstance,hc,hC,?_,?_⟩
  · simp only [remains,Set.mem_iInter,ae_all_iff]
    intro i
    have hn := Nat.succ_pos i
    have hl' := clopen_limit ht (run_clopen hn hc.le).compl
    rw [ae_iff]
    apply (measureReal_eq_zero_iff).mp
    apply tendsto_nhds_unique hl'
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually hu,
      hφ.tendsto_atTop.eventually (eventually_ge_atTop (i+1))] with n hj hn'
    rw [comp_apply,condition_apply hj.1,
      show run (φ n) c ∩ (run (i+1) c)ᶜ = ∅ from
        Set.eq_empty_of_forall_notMem fun z hz => hz.2 (run_mono hn hn' le_rfl hz.1),
      measureReal_empty,zero_div]
  intro i w
  apply le_of_tendsto (clopen_limit ht (cyl_clopen w))
  filter_upwards [hφ.tendsto_atTop.eventually hu,
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (2*i))] with n hj hn
  exact hj.2 _ hn _

end
end Collatz.Weights
