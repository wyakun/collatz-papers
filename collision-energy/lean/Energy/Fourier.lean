import Energy.Tao

/-!
# Energies of the full and primitive frequency sets

Each discrete Fourier transform acts on probability masses. A primitive
frequency at level n + 1 is represented by an integer not divisible by 3.
The Parseval formulas of the pinned dependency include arbitrary low cutoffs.
-/

namespace Energy
noncomputable section
open TaoCollatz

def masses (n : ℕ) (Y : ZMod (3^n)) : ℝ := ((syracZ n) Y).toReal
def fourier (n : ℕ) := ZMod.dft (densC n (masses n))
def primitiveEnergy (n : ℕ) : ℝ :=
  ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3^(n+1)) => ¬ 3 ∣ ξ.val), ‖fourier (n+1) ξ‖ ^ 2

theorem full_parseval (n : ℕ) :
    ∑ ξ, ‖fourier n ξ‖ ^ 2 = collision n := by
  rw [fourier, ZMod.dft_parseval, collision, mean_residues, Finset.sum_div, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [densC, Complex.norm_real, Real.norm_eq_abs, sq_abs, masses, prob_syracZ, prob]
  field_simp

lemma dev_value (n : ℕ) (Y : ZMod (3^(n+1))) :
    devC n (n+1) n.le_succ (masses (n+1)) Y =
      ((rowDiff n Y.val / 3^(n+1) : ℝ) : ℂ) := by
  have he := congrArg Complex.ofReal (fiber_syracZ_sum n (n+1) n.le_succ Y)
  rw [Complex.ofReal_sum] at he
  simp only [devC, condAvgC, densC, masses, he]
  rw [show (n:ℤ)-((n+1:ℕ):ℤ) = -1 by omega, zpow_neg_one,
    prob_syracZ,prob_syracZ,value_reduce (prob_periodic n) _ n.le_succ,
    prob,prob,rowDiff]
  push_cast
  rw [pow_succ (3:ℂ)]
  field_simp

theorem primitive_parseval (n : ℕ) : primitiveEnergy n = increment n := by
  have h := sum_norm_sq_devC_eq n (n+1) n.le_succ (masses (n+1))
  rw [highFreq, show n+1-n=1 by omega, pow_one] at h
  change _ = (3^(n+1):ℝ)⁻¹ * primitiveEnergy n at h
  rw [← mul_inv_cancel_left₀ (by positivity : (3^(n+1):ℝ) ≠ 0) (primitiveEnergy n),
    ← h, increment_diff, mean_residues, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [dev_value, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

end
end Energy
