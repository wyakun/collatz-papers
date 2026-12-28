module
public import Crossings.Gap.Characters
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Polynomial
variable {F : Type} [Field F] [Algebra F L]

/-- Formal chain rule, written as a sum to expose precisely which
coefficient derivatives occur. -/
theorem diff_eval (δ : Derivation K L L) (p : F[X]) (x : L) :
    δ (aeval x p) =
      (∑ i ∈ Finset.range (p.natDegree+1), δ (algebraMap F L (p.coeff i)) * x^i) +
      aeval x (derivative p) * δ x := by
  conv_rhs => arg 2; arg 1; rw [p.as_sum_range_C_mul_X_pow,derivative_sum]
  conv_lhs => rw [aeval_eq_sum_range,map_sum]
  simp only [map_sum,derivative_C_mul_X_pow,map_mul,map_pow,aeval_C,aeval_X,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,map_natCast]
  ring

theorem diff_implicit (δ : Derivation K L L) {p : F[X]} {x : L} (hp : aeval x p = 0) :
    aeval x (derivative p) * δ x =
      -(∑ i ∈ Finset.range (p.natDegree+1), δ (algebraMap F L (p.coeff i)) * x^i) := by
  have e := diff_eval δ p x
  rw [hp,map_zero] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem diff_implicit_ne [CharZero F] {x : L} (hx : IsAlgebraic F x) :
    aeval x (derivative (minpoly F x)) ≠ 0 :=
  (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem diff_zero [CharZero F] (δ : Derivation K L L)
    (h : ∀ c, δ (algebraMap F L c) = 0) {x : L} (hx : IsAlgebraic F x) : δ x = 0 := by
  have he := diff_implicit δ (minpoly.aeval F x)
  simp only [h,zero_mul,Finset.sum_const_zero,neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (diff_implicit_ne hx)

/-- Derivations that agree on the coefficient field agree under any
embedding of the algebraic extension. -/
theorem diff_transport {M : Type} [Field M] [Algebra K M] [Algebra F M] [CharZero F]
    (δ : Derivation K L L) (δ' : Derivation K M M) (f : L →ₐ[F] M)
    (h : ∀ c, f (δ (algebraMap F L c)) = δ' (algebraMap F M c))
    {x : L} (hx : IsAlgebraic F x) : f (δ x) = δ' (f x) := by
  have ne := (map_ne_zero f).mpr (diff_implicit_ne hx)
  have he : aeval (f x) (minpoly F x) = 0 := by
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  apply mul_left_cancel₀ ne
  rw [← map_mul, diff_implicit δ (minpoly.aeval F x), ← aeval_algHom_apply,
    diff_implicit δ' he]
  simp only [map_neg,map_sum,map_mul,map_pow,h]

/-- A derivation preserving F preserves any algebraic intermediate
field. The formula is evaluated in L. -/
theorem diff_stable [CharZero F] (δ : Derivation K L L)
    (h : ∀ c, ∃ b, δ (algebraMap F L c) = algebraMap F L b)
    {E : IntermediateField F L} {x : L} (hx : IsAlgebraic F x) (he : x ∈ E) :
    δ x ∈ E := by
  have hm (p : F[X]) : aeval x p ∈ E := by
    rw [aeval_eq_sum_range]
    refine E.sum_mem fun i _ => E.smul_mem (E.toSubalgebra.pow_mem he _)
  rw [← mul_div_cancel_left₀ (δ x) (diff_implicit_ne hx),
    diff_implicit δ (minpoly.aeval F x)]
  refine E.div_mem (E.neg_mem (E.sum_mem ?_)) (hm _)
  intro i _
  obtain ⟨b,hb⟩ := h ((minpoly F x).coeff i)
  rw [hb]
  exact E.mul_mem (E.algebraMap_mem b) (E.toSubalgebra.pow_mem he _)

/-- The coefficients of the minimal equation of an algebraic constant
are constants. Independence is used only below the leading term. -/
theorem diff_constant_coeff (δ : Derivation K L L)
    (h : ∀ c, ∃ b, δ (algebraMap F L c) = algebraMap F L b)
    {x : L} (hx : IsAlgebraic F x) (hz : δ x = 0) (j : ℕ) :
    δ (algebraMap F L ((minpoly F x).coeff j)) = 0 := by
  let p := minpoly F x
  choose b hb using h
  have he := diff_implicit δ (minpoly.aeval F x)
  rw [hz,mul_zero,Finset.sum_range_succ,(minpoly.monic hx.isIntegral).coeff_natDegree,
    map_one,Derivation.map_one_eq_zero,zero_mul,add_zero,eq_comm,neg_eq_zero] at he
  have hm : ∑ i : Fin p.natDegree, b (p.coeff i) • x^(i:ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => b (p.coeff i) • x^i)]
    simpa only [p,Algebra.smul_def,← hb] using he
  rcases lt_trichotomy j p.natDegree with hj|hj|hj
  · have hzero := Fintype.linearIndependent_iff.mp (linearIndependent_pow (K := F) x)
      (fun i => b (p.coeff i)) hm ⟨j,hj⟩
    rw [hb,hzero,map_zero]
  · rw [hj,(minpoly.monic hx.isIntegral).coeff_natDegree,map_one,Derivation.map_one_eq_zero]
  rw [coeff_eq_zero_of_natDegree_lt hj,map_zero,map_zero]

theorem diff_on_adjoin {M : Type} [Field M] [Algebra K M] (δ : Derivation K L L)
    (δ' : Derivation K M M) (f : L →ₐ[K] M) {s : Set L}
    (h : ∀ a ∈ s, f (δ a) = δ' (f a)) {x : L} (hx : x ∈ IntermediateField.adjoin K s) :
    f (δ x) = δ' (f x) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h _ hx
  | algebraMap a => rw [Derivation.map_algebraMap,map_zero,f.commutes,Derivation.map_algebraMap]
  | add x y _ _ ix iy => rw [map_add,map_add,map_add,map_add,ix,iy]
  | inv x _ ix => simp only [Derivation.leibniz_inv,smul_eq_mul,map_mul,map_neg,map_pow,
      map_inv₀,ix]
  | mul x y _ _ ix iy => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,ix,iy]

theorem diff_zero_adjoin (δ : Derivation K L L) {s : Set L}
    (h : ∀ a ∈ s, δ a = 0) {x : L} (hx : x ∈ IntermediateField.adjoin K s) :
    δ x = 0 :=
  diff_on_adjoin δ 0 (AlgHom.id K L) h hx

theorem diff_commute [CharZero K] (δ δ' : Derivation K L L) {s : Set L}
    (h : ∀ a ∈ s, δ (δ' a) = δ' (δ a)) {x : L}
    (hx : IsAlgebraic (IntermediateField.adjoin K s) x) :
    δ (δ' x) = δ' (δ x) := by
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let A := IntermediateField.adjoin K s
  have h₁ (a : A) : ⁅δ, δ'⁆ (algebraMap A L a) = 0 :=
    diff_zero_adjoin _ (fun b hb => by rw [Derivation.commutator_apply,h b hb,sub_self]) a.property
  have eq := diff_zero _ h₁ hx
  rw [Derivation.commutator_apply] at eq
  exact sub_eq_zero.mp eq

section Restrict

variable [Algebra K F] [IsScalarTower K F L]

def diffRestrict (δ : Derivation K L L) {E : IntermediateField F L}
    (h : ∀ x ∈ E, δ x ∈ E) : Derivation K E E :=
  Derivation.mk'
    { toFun := fun x => ⟨δ x,h _ x.property⟩
      map_add' := fun x y => Subtype.ext (map_add δ x.val y.val)
      map_smul' := fun c x => Subtype.ext (δ.map_smul c x.val) }
    (fun a b => Subtype.ext (δ.leibniz a.val b.val))

@[simp] theorem coe_diffRestrict (δ : Derivation K L L) {E : IntermediateField F L}
    (h : ∀ x ∈ E, δ x ∈ E) (x : E) : (diffRestrict δ h x : L) = δ (x : L) := rfl

end Restrict

end Data
end Crossings.Gap

