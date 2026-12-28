module
public import Crossings.Gap.Differentiation
public import Crossings.Gap.Conjugates
public import Crossings.Algebra
public import Mathlib.RingTheory.Smooth.IntegralClosure

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Polynomial
variable {z : L}

/-- The derivative of the monic equation evaluated at its root. -/
def jac (z : L) : L := aeval z (derivative (minpoly D.B z))

/-- A derivative version of the discriminant clearing argument.
Mathlib's implementation of Stacks Project 03GD places P'(z)y
in the integral power algebra. -/
theorem jac_clears (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) {y : L}
    (hy : y ∈ IntermediateField.adjoin D.B ({z} : Set L)) (hyO : y ∈ D.O) :
    ∃ q : Polynomial D.B, D.jac z * y = aeval z q ∧ ∀ i, (q.coeff i : L) ∈ D.O := by
  let E := IntermediateField.adjoin D.B ({z} : Set L)
  let pb := IntermediateField.adjoin.powerBasis hz.isIntegral
  let _ : Algebra.IsAlgebraic D.B E := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  let φ : Polynomial D.B →ₐ[D.R] E := (aeval (R := D.B) pb.gen).restrictScalars D.R
  have surj : Surjective φ := by
    intro a
    obtain ⟨q,hq⟩ := pb.exists_eq_aeval' a
    exact ⟨q,hq.symm⟩
  have hc (i : ℕ) : IsIntegral D.R ((minpoly D.B z).coeff i) :=
    isIntegral_algebraMap (x := (⟨_,(D.minpoly_coeff hz ho i).1⟩ : D.R))
  have hk : RingHom.ker φ.toRingHom = Ideal.span ({minpoly D.B z} : Set (Polynomial D.B)) := by
    have he : minpoly D.B z = minpoly D.B pb.gen := minpoly.algHom_eq E.val E.val.injective pb.gen
    rw [he]
    exact minpoly.ker_eval pb.isIntegral_gen
  obtain ⟨q,he,hq⟩ := exists_derivative_mul_eq_and_isIntegral_coeff surj (minpoly.monic hz.isIntegral)
    hc hk ((D.integral_iff_mem (E := E) ⟨y,hy⟩).mpr hyO)
  refine ⟨q,?_,?_⟩
  · have eq := congrArg E.val he
    rw [map_mul] at eq
    change E.val (aeval pb.gen (derivative (minpoly D.B z))) * y = E.val (aeval pb.gen q) at eq
    rw [← aeval_algHom_apply,← aeval_algHom_apply] at eq
    exact eq
  intro i
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff D.B).mp (inferInstance : IsIntegrallyClosed D.R) (hq i)
  rw [← hb]
  exact b.property

private theorem deriv_coeff_integral (q : Polynomial D.B) (hq : ∀ i, (q.coeff i : L) ∈ D.O)
    (i : ℕ) : ((derivative q).coeff i : L) ∈ D.O := by
  rw [coeff_derivative]
  have hm : (↑(i+1) : L) ∈ D.O := D.O.natCast_mem (i+1)
  simp only [Nat.cast_add,Nat.cast_one] at hm
  exact D.O.mul_mem (hq _) (by simpa using hm)

private theorem integral_eval (ho : z ∈ D.O) (q : Polynomial D.B)
    (hq : ∀ i, (q.coeff i : L) ∈ D.O) : aeval z q ∈ D.O := by
  rw [aeval_eq_sum_range]
  refine D.O.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact D.O.mul_mem (hq _) (D.O.pow_mem ho _)

private theorem integral_coeff_eval (ho : z ∈ D.O)
    {δ : Derivation K L L} (hδ : D.Diagonal δ) (q : Polynomial D.B)
    (hq : ∀ i, (q.coeff i : L) ∈ D.O) :
    (∑ i ∈ Finset.range (q.natDegree+1), δ (algebraMap D.B L (q.coeff i)) * z^i) ∈ D.O :=
  D.O.sum_mem fun i _ => D.O.mul_mem
    (D.diagonal_integral hδ (q.coeff i).property (hq _)) (D.O.pow_mem ho _)

theorem jac_mem (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) : D.jac z ∈ D.O :=
  D.integral_eval ho _ (D.deriv_coeff_integral _ (fun i => (D.minpoly_coeff hz ho i).1))

theorem jac_deriv_eval (hz : IsAlgebraic D.B z) (ho : z ∈ D.O)
    {δ : Derivation K L L} (hδ : D.Diagonal δ) (q : Polynomial D.B)
    (hq : ∀ i, (q.coeff i : L) ∈ D.O) : D.jac z * δ (aeval z q) ∈ D.O := by
  have hd : D.jac z * δ z ∈ D.O := by
    rw [jac,diff_implicit δ (minpoly.aeval D.B z)]
    exact D.O.neg_mem (D.integral_coeff_eval ho hδ _ (fun i => (D.minpoly_coeff hz ho i).1))
  have hq' := D.integral_eval ho _ (D.deriv_coeff_integral q hq)
  rw [diff_eval,mul_add,mul_left_comm (D.jac z) (aeval z (derivative q))]
  exact D.O.add_mem (D.O.mul_mem (D.jac_mem hz ho) (D.integral_coeff_eval ho hδ q hq))
    (D.O.mul_mem hq' hd)

/-- Twice the derivative denominator clears the derivative of every
integral element of the simple extension. -/
theorem jac_squared (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) {y : L}
    (hy : y ∈ IntermediateField.adjoin D.B ({z} : Set L)) (hyO : y ∈ D.O)
    {δ : Derivation K L L} (hδ : D.Diagonal δ) :
    D.jac z ^ 2 * δ y ∈ D.O := by
  obtain ⟨q,he,hq⟩ := D.jac_clears hz ho hy hyO
  have hd : D.jac z * δ (D.jac z) ∈ D.O :=
    D.jac_deriv_eval hz ho hδ _ (D.deriv_coeff_integral _ (fun i => (D.minpoly_coeff hz ho i).1))
  have h := D.jac_deriv_eval hz ho hδ q hq
  rw [← he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,
    mul_left_comm (D.jac z) y,← mul_assoc,← pow_two] at h
  simpa only [add_sub_cancel_right] using D.O.sub_mem h (D.O.mul_mem hyO hd)

variable [CharZero K]

theorem jac_ne (hz : IsAlgebraic D.B z) : D.jac z ≠ 0 := by
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact diff_implicit_ne hz

theorem jac_weight (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) (v : V) :
    (((minpoly D.B z).natDegree : ℝ) - 1) * D.w v z ≤ D.w v (D.jac z) := by
  have hn := D.jac_ne hz
  rw [jac,aeval_eq_sum_range] at hn ⊢
  refine D.w_sum v _ _ ?_ hn
  intro i _ hi
  let c := ((minpoly D.B z).coeff (i+1) : L)
  have he : (derivative (minpoly D.B z)).coeff i • z^i = c * ((i : L)+1) * z^i := by
    rw [Algebra.smul_def,coeff_derivative,map_mul,map_add (algebraMap D.B L),map_one,map_natCast]
    rfl
  rw [he] at hi ⊢
  obtain ⟨hci,hi⟩ := mul_ne_zero_iff.mp hi
  obtain ⟨hc,hnat⟩ := mul_ne_zero_iff.mp hci
  have hw : D.w v ((i : L)+1) = 0 := by simpa using D.w_const v ((i : K)+1)
  rw [D.w_mul _ _ _ hci hi,D.w_mul _ _ _ hc hnat,hw,D.w_pow]
  have h := (D.minpoly_coeff hz ho (i+1)).2 hc v
  rw [Nat.cast_add,Nat.cast_one] at h
  unfold c
  linarith

theorem jac_cost (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) :
    D.e (D.jac z)⁻¹ ≤ (((minpoly D.B z).natDegree : ℝ) - 1) * D.e z⁻¹ := by
  rw [D.e_inv _ (D.jac_mem hz ho), D.e_inv _ ho, mul_neg, neg_le_neg_iff, ← tsum_mul_left]
  exact ((D.summable z).mul_left _).tsum_le_tsum (D.jac_weight hz ho) (D.summable _)

omit [CharZero K] in
theorem e_cleared {x a : L} (ha : a ≠ 0) (h : a^2*x ∈ D.O) :
    D.e x ≤ 2 * D.e a⁻¹ := by
  calc
    D.e x = D.e ((a^2*x) * (a⁻¹ * a⁻¹)) := by
      congr 1
      field_simp
    _ ≤ D.e (a^2*x) + D.e (a⁻¹*a⁻¹) := D.e_mul _ _
    _ ≤ _ := by rw [(D.e_eq_zero _).mpr h]; linarith [D.e_mul a⁻¹ a⁻¹]

/-- The generators used in the contradiction argument of Lemma 3.2. -/
def Short (E : IntermediateField D.B L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ z ∈ E, z ∈ D.O ∧ D.e z⁻¹ < ε ∧
    IntermediateField.adjoin D.B ({z} : Set L) = E

/-- Arbitrarily small integral generators force every diagonal
derivation to preserve integrality in the extension. -/
theorem preserve {E : IntermediateField D.B L} [FiniteDimensional D.B E] (hs : D.Short E)
    {δ : Derivation K L L} (hδ : D.Diagonal δ) {y : L} (hy : y ∈ E) (hyO : y ∈ D.O) :
    δ y ∈ D.O := by
  rw [← D.e_eq_zero]
  apply Crossings.vanishing_cost _ (D.e_nonneg _)
  intro ε hε
  let b : ℝ := Module.finrank D.B E
  have hb : 0 < b := by unfold b; exact_mod_cast Module.finrank_pos (R := D.B) (M := E)
  obtain ⟨z,hz,ho,he,eq⟩ := hs (ε/b) (div_pos hε hb)
  have alg : IsAlgebraic D.B z :=
    (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : E)).algHom E.val
  have deg : ((minpoly D.B z).natDegree : ℝ) = b := by
    rw [← IntermediateField.adjoin.finrank alg.isIntegral,eq]
  have hu := D.jac_cost alg ho
  rw [deg] at hu
  refine ⟨D.e (D.jac z)⁻¹,?_,D.e_cleared (D.jac_ne alg)
    (D.jac_squared alg ho (eq.symm ▸ hy) hyO hδ)⟩
  exact hu.trans_lt (by linarith [(lt_div_iff₀ hb).mp he,D.e_nonneg z⁻¹])

end Data
end Crossings.Gap

