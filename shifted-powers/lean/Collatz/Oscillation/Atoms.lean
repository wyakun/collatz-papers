module

public import Collatz.Oscillation.Curve
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {q z u : ℝ} {d : ℕ}

/-- The subprobability supported by endpoints of strictly positive words. -/
def positiveLaw (q : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ w ∈ paths n, ENNReal.ofReal (weight q w) • Measure.dirac (standard.rise w)

def atoms (d : ℕ) : Measure ℝ :=
  ENNReal.ofReal (anchor d) • Measure.sum (positiveLaw (bias d))

lemma positiveLaw_apply (hq : Bias q) (n : ℕ) (s : Set ℝ) :
    positiveLaw q n s = ENNReal.ofReal
      (∑ w ∈ paths n, if standard.rise w ∈ s then weight q w else 0) := by
  rw [positiveLaw,sum_apply,ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro w _
    rw [smul_apply,smul_eq_mul,Measure.dirac_apply]
    simp [Set.indicator,apply_ite ENNReal.ofReal]
  intro w _
  split
  · exact weight_nonneg hq _
  exact le_rfl

theorem positiveLaw_Iio (hq : Bias q) (n : ℕ) (u : ℝ) :
    positiveLaw q n (Set.Iio u) = ENNReal.ofReal (upto q u n) := by
  rw [positiveLaw_apply hq,upto_paths]
  simp only [Set.mem_Iio]

theorem positiveLaw_atom (hq : Bias q) (n : ℕ) (u : ℝ) :
    positiveLaw q n {u} = ENNReal.ofReal (standard.Q q n u) := by
  rw [positiveLaw_apply hq,Q_paths]
  simp only [Set.mem_singleton_iff]

lemma positiveLaw_total (hq : Bias q) (n : ℕ) :
    positiveLaw q n Set.univ = ENNReal.ofReal (positiveMass q n) := by
  rw [positiveLaw_apply hq]
  simp [positiveMass,law,paths]

theorem atoms_Iio (hd : 2 ≤ d) (u : ℝ) :
    atoms d (Set.Iio u) = ENNReal.ofReal (cdf d u) := by
  rw [atoms,smul_apply,smul_eq_mul,Measure.sum_apply _ measurableSet_Iio,cdf_series hd,
    ENNReal.ofReal_mul (anchor_pos hd).le,
    ENNReal.ofReal_tsum_of_nonneg (upto_nonneg (bias_tilt hd).bias u) (cdf_sum hd u)]
  simp only [positiveLaw_Iio (bias_tilt hd).bias]

theorem atoms_Ico (hd : 2 ≤ d) (u : ℝ) :
    atoms d (Set.Ico 0 u) = ENNReal.ofReal (cdf d u) := by
  rw [← atoms_Iio hd,atoms,smul_apply,smul_apply,
    Measure.sum_apply _ measurableSet_Ico,Measure.sum_apply _ measurableSet_Iio]
  congr 1
  apply tsum_congr
  intro n
  rw [positiveLaw_apply (bias_tilt hd).bias,positiveLaw_apply (bias_tilt hd).bias]
  congr 1
  apply sum_congr rfl
  intro w hw
  simp only [Set.mem_Ico,Set.mem_Iio,(paths_mem hw).2.nonneg,true_and]

theorem atoms_prob (hd : 3 ≤ d) : IsProbabilityMeasure (atoms d) := by
  constructor
  have hq := (tilt_qd hd).bias
  have hl := qd_lt_slope hd
  have he := congrArg ENNReal.ofReal (maximum_total hq hl)
  rw [ENNReal.ofReal_mul (noRise_pos hq hl).le,ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg (positiveMass_nonneg hq) (positiveMass_sum hq hl)] at he
  rw [atoms,smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ]
  simpa only [bias,anchor,ite_eq_right (by omega : d ≠ 2),positiveLaw_total hq] using he

lemma zeroLaw (q : ℝ) : positiveLaw q 0 = Measure.dirac 0 := by
  have h : paths 0 = {[]} := by
    have hu : standard.Up [] := by intro a b he ha; simp [ha] at he
    ext w
    simp [paths]
    rintro rfl
    exact hu
  simp [positiveLaw,h,weight]

theorem atoms_zero (hd : 2 ≤ d) : atoms d {0} = ENNReal.ofReal (anchor d) := by
  have he (n : ℕ) : positiveLaw (bias d) n {0} =
      if n = 0 then (1:ℝ≥0∞) else 0 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h,zeroLaw]
    rw [positiveLaw_atom (bias_tilt hd).bias,
      Q_empty _ _ h le_rfl,ENNReal.ofReal_zero,ite_eq_right h.ne']
  rw [atoms,smul_apply,smul_eq_mul,Measure.sum_apply_of_countable]
  simp [he]

lemma positiveLaw_integrable (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (positiveLaw q n) := by
  rw [positiveLaw,integrable_finsetSum_measure]
  exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure (by finiteness)

lemma positiveLaw_integral (hq : Bias q) (n : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂positiveLaw q n = ∑ w ∈ paths n, weight q w * f (standard.rise w) := by
  unfold positiveLaw
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp (positiveLaw_integrable q n f))]
  apply sum_congr rfl
  intro w _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (weight_nonneg hq _),integral_dirac,smul_eq_mul]

lemma atom_integral (hq : Tilt q) (n : ℕ) :
    (∫ x, Z q ^ x ∂positiveLaw q n) = massAt q n * Z q ^ phase n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [zeroLaw,integral_dirac,rpow_zero,massAt_zero,phase_zero,rpow_one,
      div_mul_cancel₀ _ hq.odds.1.ne']
  rw [positiveLaw_integral hq.bias,massAt_paths hq hn,sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [rise_eq (paths_mem hw).1 (paths_mem hw).2 hn,rpow_add hq.odds.1,rpow_natCast]
  ring

lemma transformed_sum (hd : 2 ≤ d) :
    Summable fun n => massAt (bias d) n * Z (bias d)^phase n := by
  have ht := bias_tilt hd
  exact (massAt_sum ht (bias_le hd)).of_nonneg_of_le
    (fun n => mul_nonneg (massAt_nonneg ht _) (rpow_pos_of_pos ht.odds.1 _).le)
    (fun n => mul_le_of_le_one_right (massAt_nonneg ht _) (cyclic_bound ht _).2)

lemma atom_integrable (hd : 2 ≤ d) :
    Integrable (fun x : ℝ => Z (bias d)^x) (Measure.sum (positiveLaw (bias d))) := by
  apply integrable_sum_measure (fun i => positiveLaw_integrable _ _ _)
  have he (x : ℝ) : ‖Z (bias d)^x‖ = Z (bias d)^x := by
    rw [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos (bias_tilt hd).odds.1 _)]
  simp only [he,atom_integral (bias_tilt hd)]
  exact transformed_sum hd

theorem integral_atoms (hd : 2 ≤ d) :
    (∫ x, Z (bias d)^x ∂atoms d) =
      anchor d * ∑' n, massAt (bias d) n * Z (bias d)^phase n := by
  rw [atoms,integral_smul_measure,ENNReal.toReal_ofReal (anchor_pos hd).le,
    smul_eq_mul,integral_sum_measure (atom_integrable hd)]
  simp only [atom_integral (bias_tilt hd)]

end

end Collatz.Oscillation
