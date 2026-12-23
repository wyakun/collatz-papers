module

public import Collatz.Boundary.Rays
public import Collatz.Boundary.Coefficients

/-!
# Rotation frequencies indexed by all integers

The integral, the formula for its value and the radial limits use the
same sign convention as Theorem 6.7 and Corollary 6.9.
-/

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Real MeasureTheory Powers Rates Collatz.Oscillation
open scoped ComplexConjugate

noncomputable section

def phaseCoeff (g : ℝ → ℝ) (j : ℤ) :=
  ∫ x, (g x : ℂ) * Complex.exp (-(j:ℂ) * (2 * π * Complex.I) * x) ∂uniformLaw

def rayPoint (d : ℕ) (j : ℤ) := (exp (rate d) : ℂ) * direction 1 ^ j

private lemma signs (j : ℤ) : ∃ n : ℕ, j = (n:ℤ) ∨ j = -(n:ℤ) := by
  cases j with
  | ofNat n => exact ⟨n, Or.inl rfl⟩
  | negSucc n => exact ⟨n+1, Or.inr (by omega)⟩

lemma phaseCoeff_nat (g : ℝ → ℝ) (n : ℕ) :
    phaseCoeff g n = ∫ x, (g x : ℂ) * character n x ∂uniformLaw := by
  simp [phaseCoeff, character, freq]

lemma phaseCoeff_neg (g : ℝ → ℝ) (n : ℕ) :
    phaseCoeff g (-(n:ℤ)) = conj (phaseCoeff g n) := by
  rw [phaseCoeff_nat, ← integral_conj]
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  simp [phaseCoeff, character, freq, ← Complex.exp_conj, h2]

lemma rayPoint_nat (d n : ℕ) : rayPoint d n = point d n := by
  rw [rayPoint, zpow_natCast, direction_pow, point]

lemma rayPoint_neg (d n : ℕ) : rayPoint d (-(n:ℤ)) = conj (point d n) := by
  rw [rayPoint, orbit_negative, point, map_mul, Complex.conj_ofReal]

lemma fair_conj (z : ℂ) : conj (fairSeries z) = fairSeries (conj z) := by
  simp only [fairSeries, Complex.conj_tsum, map_mul, map_pow, Complex.conj_ofReal]

variable {d : ℕ}

/-- The denominator is log(1/Z) + 2πij, also at negative frequencies. -/
theorem phaseCoeff_formula (hd : 2 ≤ d) (j : ℤ) :
    phaseCoeff (profile d) j = ((factorL d * anchor d : ℝ) : ℂ) *
      (fairSeries (rayPoint d j) /
        ((log (1 / Z (bias d)) : ℂ) + (j:ℂ) * (2 * π * Complex.I))) := by
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  rw [one_div, log_inv, Complex.ofReal_neg]
  obtain ⟨n, rfl | rfl⟩ := signs j
  · rw [phaseCoeff_nat, rayPoint_nat, ← transform, transform_eq hd]
    simp [exponent, freq, add_comm]
  · rw [phaseCoeff_neg, phaseCoeff_nat, rayPoint_neg, ← transform, transform_eq hd,
      map_mul, Complex.conj_ofReal, map_div₀, fair_conj]
    simp [exponent, freq, h2, add_comm]

theorem phaseCoeff_order (hd : 2 ≤ d) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ j : ℤ,
      l/(1+j.natAbs) ≤ ‖phaseCoeff (profile d) j‖ ∧
      ‖phaseCoeff (profile d) j‖ ≤ u/(1+j.natAbs) := by
  obtain ⟨l,u,hl,hu,h⟩ := coefficient_order hd
  refine ⟨l,u,hl,hu, fun j => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := signs j
  · simpa [phaseCoeff_nat, transform] using h n
  · simpa [phaseCoeff_neg, phaseCoeff_nat, transform] using h n

theorem higher_radial_int (hd : 3 ≤ d) (j : ℤ) :
    Tendsto (fun r : ℝ => (1-(r:ℂ)) * generating d (r * rayPoint d j))
      (𝓝[<] 1) (𝓝 (phaseCoeff (profile d) j)) := by
  obtain ⟨n, rfl | rfl⟩ := signs j
  · rw [rayPoint_nat, phaseCoeff_nat]
    exact radial_limit hd n
  · rw [rayPoint_neg, phaseCoeff_neg, phaseCoeff_nat]
    exact higher_negative hd n

theorem square_radial_int (j : ℤ) :
    Tendsto (fun r : ℝ => (↑(√(1-r)):ℂ) * deriv (generating 2) (r * rayPoint 2 j))
      (𝓝[<] 1) (𝓝 ((↑(√π):ℂ) * phaseCoeff (profile 2) j / rayPoint 2 j)) := by
  obtain ⟨n, rfl | rfl⟩ := signs j
  · rw [rayPoint_nat, phaseCoeff_nat]
    exact square_deriv n
  · rw [rayPoint_neg, phaseCoeff_neg, phaseCoeff_nat]
    exact square_negative n

theorem conditional_radial_int (hd : 2 ≤ d) (j : ℤ) :
    phaseCoeff (curve d) j ≠ 0 ∧
    Tendsto (fun r : ℝ => (clock d r:ℂ) * gf (conditional d) (r * direction 1 ^ j))
      (𝓝[<] 1) (𝓝 (phaseCoeff (curve d) j)) := by
  obtain ⟨n, rfl | rfl⟩ := signs j
  · rw [zpow_natCast, direction_pow, phaseCoeff_nat]
    exact ⟨curveCoeff_ne hd n, conditional_radial hd n⟩
  · rw [orbit_negative, phaseCoeff_neg, phaseCoeff_nat]
    exact ⟨fun h => curveCoeff_ne hd n (by simpa [curveCoeff] using congrArg conj h),
      conditional_negative hd n⟩

end

end Collatz.Boundary
