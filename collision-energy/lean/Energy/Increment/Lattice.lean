module

public import Energy.Increment.Precision

@[expose] public section

/-! The strict tail of the tilted sum, with the sawtooth displayed at
the original argument. Take the starting depth zero in the uniform
cell estimate. -/

namespace Energy.Increment.Grid
open Height Edge Gaussian Real
noncomputable section

theorem lattice_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ x y : ℝ, y = unit n*x →
    |expect n (fun i => if x < (n:ℝ)/2-3/2*i then 1 else 0) - upper y -
      unit n * (pdf y * (phase (x-n/2)-1/3-5/12*y^2))| ≤ C/n := by
  obtain ⟨A,hA,ha⟩ := cell_expansion
  obtain ⟨B,hB,hb⟩ := hermite_decay.bound
  obtain ⟨D,hD,hd⟩ := c₁_decay.bound
  refine ⟨A+(4*B+2*D)/2,by positivity,fun n hn x y hy => ?_⟩
  have hh : short (n+0) 0 := by
    have ht : unit n ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by exact_mod_cast hn))
    norm_num [short,scale]
    linarith
  have hv : value 0 0 = 0 := by simp [value,loc,rho,table]
  have h := ha n 0 hn (Nat.zero_le _) hh 0 x
  simp only [Nat.cast_zero,hv,sub_zero,phaseSum,zero_div,add_zero,
    zero_add,secondJet,lead_eq,← hy] at h
  let z := phase (x-n/2)
  have h1 : |hermite y * z^2 - c₁ y * z| ≤ 4*B+2*D := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_pow]
    have hz : |z| ≤ 2 := phase_le _
    linarith only [mul_le_mul (hb y) (pow_le_pow_left₀ (abs_nonneg z) hz 2)
      (sq_nonneg _) hB,mul_le_mul (hd y) hz (abs_nonneg _) hD]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ unit n^2/2 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ unit n^2/2 by positivity)] at h2
  rw [← abs_mul,abs_of_nonneg (show 0 ≤ unit n^2/2 by positivity),unit_sq] at h2
  rw [← clock_eq]
  rw [unit_sq] at h
  unfold z at h2
  rw [add_div,div_eq_mul_inv ((4*B+2*D)/2)]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp h2).1,(abs_le.mp h2).2])

end
end Energy.Increment.Grid
