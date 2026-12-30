module

public import CollatzRank.RootAction
public import CollatzRank.SlopeFilter

/-! Integer divisors of an eventually geometric recurrence. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

def intFilter (P : ℤ[X]) (u : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * u (t+j)

theorem intFilter_cast (P : ℤ[X]) {u : ℕ → ℤ} {y : ℕ → ℚ} {t : ℕ}
    (h : ∀ j ≤ P.natDegree, y (t+j) = u (t+j)) :
    (intFilter P u t:ℚ) = act (ratPoly P) y t := by
  rw [intFilter,act_int_range,Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Int.cast_mul, h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem divisor_unit {P : ℤ[X]} {s p : ℕ} {a : ℤ}
    (hp : 0 < p) (hd : P ∣ X^s*(X^p-C a)) :
    P.leadingCoeff = 1 ∨ P.leadingCoeff = -1 := by
  have hl := leadingCoeff_dvd_leadingCoeff hd
  rw [((monic_X_pow s).mul (monic_X_pow_sub_C a hp.ne')).leadingCoeff] at hl
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one hl)

theorem power_divisor_bound {P : ℤ[X]} {s p : ℕ} {a M A B : ℤ}
    (hp : 0 < p) (hd : P ∣ X^s*(X^p-C a))
    (ha : |a| ≤ M^p) (hm : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {u : ℕ → ℤ} (hu : ∀ j ≤ P.natDegree, |u j| ≤ A*B^j) :
    |intFilter P u 0| ≤ A*(B+M)^P.natDegree := by
  let f := Int.castRingHom ℂ
  let q := P.map f
  have hdeg : q.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective _
  have hlead : ‖q.leadingCoeff‖ = 1 := by
    rw [show q = P.map f from rfl, leadingCoeff_map_of_injective Int.cast_injective]
    rcases divisor_unit hp hd with he | he <;> simp [he]
  have hr (z : ℂ) (hz : q.IsRoot z) : ‖z‖ ≤ (M:ℝ) := by
    have hz' := hz.dvd (Polynomial.map_dvd f hd)
    simp only [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_pow, map_X, map_C, eval_mul, eval_pow, eval_X, eval_sub, eval_C] at hz'
    rcases mul_eq_zero.mp hz' with h | h
    · have hz₀ : z = 0 := by by_contra hne; exact pow_ne_zero _ hne h
      rw [hz₀,norm_zero]
      exact_mod_cast hm
    · have he : ‖z‖^p ≤ (M:ℝ)^p := by
        rw [← norm_pow,sub_eq_zero.mp h, show f a = (a:ℂ) from rfl,Complex.norm_intCast]
        exact_mod_cast ha
      exact le_of_pow_le_pow_left₀ hp.ne' (by exact_mod_cast hm) he
  let v : ℕ → ℂ := fun t => u t
  have hv (j : ℕ) (hj : j ≤ q.natDegree) : ‖v j‖ ≤ (A:ℝ)*(B:ℝ)^j := by
    rw [hdeg] at hj
    rw [show v j = (u j:ℂ) from rfl,Complex.norm_intCast]
    exact_mod_cast hu j hj
  have he : act q v 0 = (intFilter P u 0 : ℂ) := by
    rw [act_range q v 0 (n := P.natDegree+1) (by omega),intFilter,Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Int.cast_mul,show q = P.map f from rfl,coeff_map];rfl
  have h := complex_act_bound hlead (by exact_mod_cast hA : 0 ≤ (A:ℝ))
    (by exact_mod_cast hB : 0 ≤ (B:ℝ)) (by exact_mod_cast hm : 0 ≤ (M:ℝ)) hr hv
  rw [he,hdeg,Complex.norm_intCast] at h
  exact_mod_cast h

end
end CollatzRank
