module

public import Collatz.Oscillation.Atoms
public import Collatz.Oscillation.Walk

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {q z u : ℝ} {d : ℕ}

open ProbabilityTheory

lemma tilt_expectation (q u : ℝ) (n : ℕ) :
    E q (fun w : Bits n => price q (u-height slope 1 w n)) = eta q^n * price q u := by
  induction n generalizing u with
  | zero => simp [E_const]
  | succ n ih =>
    rw [E_step]
    have hh (b : Bool) (w : Bits n) :
        u-height slope 1 (startBit b w) (n+1) =
          (u+slope-b.toNat)-height slope 1 w n := by
      rw [height_step b w le_rfl]
      ring
    simp only [hh,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero,sub_zero,ih]
    rw [pow_succ,mul_assoc,← price_step]
    ring

theorem high_time (hq : Bias q) (hl : q < slope) (n : ℕ) :
    iid hq {ω | 0 ≤ walk ω n} ≤ ENNReal.ofReal (eta q^n) := by
  rw [show {ω | 0 ≤ walk ω n} = {ω | 0 ≤ height slope 1 (read n ω) n} from rfl,
    prefix_law hq (fun w : Bits n => 0 ≤ height slope 1 w n)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (E_mono hq (g := fun w : Bits n => price q (0-height slope 1 w n)) ?_)
    ((tilt_expectation _ _ _).trans (by simp [price])).le
  intro w
  split
  · exact price_closed hl (by linarith)
  exact (price_pos _ _).le

theorem late_crossing (hq : Bias q) (hl : q < slope) (n : ℕ) :
    iid hq {ω | ∃ j > n, 0 ≤ walk ω j} ≤ ENNReal.ofReal (eta q^(n+1) / (1-eta q)) := by
  let A := fun i : ℕ => {ω | 0 ≤ walk ω (i+(n+1))}
  have he : {ω | ∃ j > n, 0 ≤ walk ω j} ⊆ ⋃ i, A i := by
    rintro ω ⟨j,hj,hw⟩
    refine Set.mem_iUnion.mpr ⟨j-(n+1),?_⟩
    unfold A
    rwa [Nat.sub_add_cancel hj]
  have h := eta_bias hq hl
  have hs := (summable_nat_add_iff (n+1)).mpr (summable_geometric_of_lt_one h.1.le h.2)
  refine ((measure_mono he).trans (measure_iUnion_le _)).trans ?_
  refine (tsum_le_tsum (fun i => high_time hq hl (i+(n+1)))).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (pow_pos h.1 _).le) hs]
  simp_rw [pow_add,tsum_mul_right,tsum_geometric_of_lt_one h.1.le h.2,div_eq_inv_mul]

def maximum (ω : Stream) := ⨆ n, walk ω n

lemma maximum_meas : Measurable maximum := Measurable.iSup walk_meas

lemma eventually_negative (hq : Bias q) (hl : q < slope) :
    ∀ᵐ ω ∂iid hq, ∀ᶠ n in atTop, walk ω n < 0 := by
  let A := fun n => {ω | 0 ≤ walk ω n}
  have h := eta_bias hq hl
  have ht : ∑' n, iid hq (A n) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (tsum_le_tsum (fun i => high_time hq hl i))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (pow_pos h.1 _).le)
      (summable_geometric_of_lt_one h.1.le h.2)]
    exact ENNReal.ofReal_lt_top
  exact (ae_eventually_notMem ht).mono fun _ he => he.mono fun _ hx => not_le.mp hx

theorem peak_attained (hq : Bias q) (hl : q < slope) :
    ∀ᵐ ω ∂iid hq, ∃! n, (∀ i, walk ω i ≤ walk ω n) ∧ walk ω n = maximum ω := by
  filter_upwards [eventually_negative hq hl] with ω h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨m,_,hm⟩ := exists_max_image (range (N+1)) (walk ω) (nonempty_range_iff.mpr (by omega))
  have hp : 0 ≤ walk ω m := by simpa only [walk_zero] using hm 0 (mem_range.mpr (by omega))
  have hu (i : ℕ) : walk ω i ≤ walk ω m := by
    rcases le_or_gt N i with hi|hi
    · exact (hN _ hi).le.trans hp
    exact hm _ (mem_range.mpr (by omega))
  have he : maximum ω = walk ω m := by
    have ht : IsGreatest (Set.range (walk ω)) (walk ω m) :=
      ⟨⟨_,rfl⟩,by rintro _ ⟨i,rfl⟩; exact hu i⟩
    exact ht.csSup_eq
  exact ⟨m,⟨hu,he.symm⟩,fun i hi => walk_injective ω (hi.2.trans he)⟩

theorem maximum_cdf (hq : Bias q) (hl : q < slope) (u : ℝ) :
    (iid hq).map maximum (Set.Iio u) = ENNReal.ofReal (psi q u) := by
  have ht : Antitone (staysBelow u) := by
    intro n m h ω hw i hi
    exact hw i (hi.trans h)
  have hh := tendsto_measure_iInter_atTop (μ := iid hq)
    (fun n => (staysBelow_meas u n).nullMeasurableSet) ht ⟨0,measure_ne_top _ _⟩
  have hs : iid hq (⋂ n, staysBelow u n) = ENNReal.ofReal (psi q u) := by
    apply tendsto_nhds_unique hh
    exact (ENNReal.tendsto_ofReal (psi_limit hq u)).congr (fun n => (below_law hq u n).symm)
  rw [Measure.map_apply maximum_meas measurableSet_Iio,← hs]
  apply measure_congr
  filter_upwards [peak_attained hq hl] with ω hω
  obtain ⟨n,⟨hm,he⟩,_⟩ := hω
  rw [Set.mem_preimage,Set.mem_Iio,← he,Set.mem_iInter]
  exact ⟨fun h _ i _ => (hm i).trans_lt h,fun h => h n n le_rfl⟩

/-- Identification as measures, including every atom. -/
theorem maximum_law (hd : 3 ≤ d) :
    (iid (tilt_qd hd).bias).map maximum = atoms d := by
  have hμ : IsProbabilityMeasure ((iid (tilt_qd hd).bias).map maximum) :=
    (Measure.isProbabilityMeasure_map_iff maximum_meas.aemeasurable).mpr inferInstance
  have := atoms_prob hd
  apply Measure.ext_of_Ici
  intro x
  rw [← Set.compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,measure_univ,
    maximum_cdf _ (qd_lt_slope hd),atoms_Iio (by omega : 2 ≤ d),cdf,
    ite_eq_right (by omega : d ≠ 2)]

theorem noRise_eq (hd : 3 ≤ d) :
    (iid (tilt_qd hd).bias) {ω | maximum ω = 0} = ENNReal.ofReal (noRise (qd d)) := by
  rw [← show ((iid (tilt_qd hd).bias).map maximum) {0} =
      (iid (tilt_qd hd).bias) {ω | maximum ω = 0} from
        Measure.map_apply maximum_meas (measurableSet_singleton _),maximum_law hd,
      atoms_zero (by omega : 2 ≤ d),anchor,ite_eq_right (by omega : d ≠ 2)]

end

end Collatz.Oscillation
