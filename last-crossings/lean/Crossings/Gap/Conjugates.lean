module
public import Crossings.Gap.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Discriminant

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)


/-- The ring of integral elements in the bounded-product field B. -/
def R : Subalgebra K D.B := D.O.comap D.B.val

@[simp] theorem mem_R (x : D.B) : x ∈ D.R ↔ (x : L) ∈ D.O := Iff.rfl

theorem algebra_le_O : Algebra.adjoin K D.products ≤ D.O := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨g,hg,rfl⟩
  exact D.units _ hg

theorem algebra_le_B : Algebra.adjoin K D.products ≤ D.B.toSubalgebra := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨g,hg,rfl⟩
  exact D.unit_mem hg

instance instFractionRing : IsFractionRing D.R D.B := by
  apply IsFractionRing.of_field
  intro z
  have hz := D.generate.le z.property
  obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨⟨x,D.algebra_le_B hx⟩,D.algebra_le_O hx⟩,
    ⟨⟨y,D.algebra_le_B hy⟩,D.algebra_le_O hy⟩,Subtype.ext e⟩

/-- The canonical inclusion R → O. -/
def RtoO : D.R →+* D.O where
  toFun x := ⟨x.val.val,x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance instIntegrallyClosed : IsIntegrallyClosed D.R := by
  refine (isIntegrallyClosed_iff D.B).mpr fun {x} hx => ?_
  exact ⟨⟨x,D.integral _ (IsIntegral.map_of_comp_eq D.RtoO (algebraMap D.B L) rfl hx)⟩,rfl⟩

theorem mem_of_integral {z : L} (hz : IsIntegral D.R z) : z ∈ D.O :=
  D.integral _ (IsIntegral.map_of_comp_eq D.RtoO (RingHom.id L) rfl hz)

theorem integral_of_mem {z : L} (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) :
    IsIntegral D.R z := by
  have lift : minpoly D.B z ∈ Polynomial.lifts (algebraMap D.R D.B) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun j => ⟨⟨_,(D.minpoly_coeff hz ho j).1⟩,rfl⟩
  obtain ⟨p,(hp : p.map (algebraMap D.R D.B) = minpoly D.B z)⟩ := lift
  refine ⟨p,Polynomial.monic_of_injective (IsFractionRing.injective D.R D.B)
    (hp.symm ▸ minpoly.monic hz.isIntegral),?_⟩
  change Polynomial.aeval z p = 0
  rw [← Polynomial.aeval_map_algebraMap D.B,hp,minpoly.aeval]

theorem integral_iff_mem {E : IntermediateField D.B L} [Algebra.IsAlgebraic D.B E] (x : E) :
    IsIntegral D.R x ↔ (x : L) ∈ D.O := by
  let f := E.val.restrictScalars D.R
  rw [← isIntegral_algHom_iff f f.injective]
  have hx : IsAlgebraic D.B (x : L) :=
    (Algebra.IsAlgebraic.isAlgebraic x).algHom E.val
  exact ⟨fun h => D.mem_of_integral h,fun h => D.integral_of_mem hx h⟩

/-- Clearing the denominator of a single algebraic element. -/
theorem clear_algebraic {z : L} (hz : IsAlgebraic D.B z) :
    ∃ c : D.B, c ≠ 0 ∧ (c : L) ∈ D.O ∧ (c : L) * z ∈ D.O := by
  obtain ⟨c,hc,hint⟩ := ((IsFractionRing.isAlgebraic_iff D.R D.B L).mpr hz).exists_integral_multiple
  exact ⟨c.val,(map_ne_zero_iff _ (IsFractionRing.injective D.R D.B)).mpr hc,c.property,
    D.mem_of_integral hint⟩

section Conjugates

variable {Ω : Type*} [Field Ω] [Algebra D.B Ω] (v : V) (q : Ω → ℝ)
    (mul : ∀ a b, a ≠ 0 → b ≠ 0 → q (a*b) = q a + q b)
    (add : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → min (q a) (q b) ≤ q (a+b))
    (extendsB : ∀ c : D.B, q (algebraMap D.B Ω c) = D.w v (c : L))

include add in
private theorem strict_sum {r : ℝ} {s : Finset ℕ} (f : ℕ → Ω)
    (h : ∀ i ∈ s, f i ≠ 0 → r < q (f i)) (nz : ∑ i ∈ s, f i ≠ 0) :
    r < q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at nz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at nz ⊢
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    specialize h i (Finset.mem_insert_self ..)
    by_cases hz : f i = 0
    · rw [hz,zero_add] at nz ⊢
      exact ih nz
    by_cases hs : ∑ j ∈ s, f j = 0
    · rw [hs,add_zero]
      exact h hz
    exact (lt_min (h hz) (ih hs)).trans_le (add _ _ hz hs nz)

include mul add extendsB in
private theorem lower_root {z : L} (hz : IsAlgebraic D.B z) (ho : z ∈ D.O)
    {x : Ω} (hx : x ≠ 0) (he : Polynomial.aeval x (minpoly D.B z) = 0) :
    D.w v z ≤ q x := by
  by_contra! h
  have q1 : q 1 = 0 := by simpa using extendsB 1
  have qneg : q (-1) = 0 := by simpa [D.w_neg] using extendsB (-1)
  have hp (j : ℕ) : q (x^j) = (j : ℝ) * q x := by
    induction j with
    | zero => simp [q1]
    | succ j ih =>
      rw [pow_succ,mul _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]
  let p := minpoly D.B z
  let f := fun j => p.coeff j • x^j
  have eq : ∑ j ∈ Finset.range p.natDegree, f j = -x^p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,
      (minpoly.monic hz.isIntegral).coeff_natDegree,one_smul] at he
    exact eq_neg_of_add_eq_zero_left he
  have lt : q (x^p.natDegree) < q (∑ j ∈ Finset.range p.natDegree, f j) := by
    apply strict_sum _ add
    · intro j hj hn
      have hc : (p.coeff j : L) ≠ 0 := by
        intro hc
        have hz : p.coeff j = 0 := Subtype.ext hc
        exact hn (by simp [f,hz])
      have hq : algebraMap D.B Ω (p.coeff j) ≠ 0 :=
        (map_ne_zero _).mpr (fun h => hc (h ▸ rfl))
      have bound := (D.minpoly_coeff hz ho j).2 hc v
      have hjr : (j : ℝ) < p.natDegree := by exact_mod_cast Finset.mem_range.mp hj
      unfold f
      rw [Algebra.smul_def,mul _ _ hq (pow_ne_zero _ hx),extendsB,hp,hp]
      have hlt := mul_lt_mul_of_pos_left h (sub_pos.mpr hjr)
      change ((p.natDegree : ℝ) - j) * D.w v z ≤ D.w v (p.coeff j : L) at bound
      linarith
    · rw [eq]
      exact neg_ne_zero.mpr (pow_ne_zero _ hx)
  rw [eq, ← neg_one_mul, mul _ _ (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hx),
    qneg,zero_add] at lt
  exact lt.false

include mul add extendsB in
private theorem lower_embedding {E : IntermediateField D.B L}
    [Algebra.IsAlgebraic D.B E] (f : E →ₐ[D.B] Ω) {x : E} (hx : x ≠ 0) :
    D.w v (x : L) ≤ q (f x) := by
  have hz : IsAlgebraic D.B (x : L) := (Algebra.IsAlgebraic.isAlgebraic x).algHom E.val
  obtain ⟨c,hc,_,ho⟩ := D.clear_algebraic hz
  let y : E := algebraMap D.B E c * x
  have hy : y ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hc) hx
  have hzy : IsAlgebraic D.B (y : L) := (Algebra.IsAlgebraic.isAlgebraic y).algHom E.val
  have he : Polynomial.aeval (f y) (minpoly D.B (y : L)) = 0 := by
    rw [Polynomial.aeval_algHom_apply,show minpoly D.B (y : L) = minpoly D.B y from
      minpoly.algHom_eq E.val E.val.injective y,minpoly.aeval,
      map_zero]
  have bound := D.lower_root v q mul add extendsB hzy ho ((map_ne_zero f).mpr hy) he
  change D.w v ((c : L) * (x : L)) ≤ q (f (algebraMap D.B E c * x)) at bound
  have hc' : (c : L) ≠ 0 := (map_ne_zero D.B.val).mpr hc
  have hx' : (x : L) ≠ 0 := (map_ne_zero E.val).mpr hx
  rw [D.w_mul _ _ _ hc' hx', map_mul,
    f.commutes, mul _ _ ((map_ne_zero (algebraMap D.B Ω)).mpr hc) ((map_ne_zero f).mpr hx),extendsB] at bound
  exact le_of_add_le_add_left bound

include mul add extendsB in
theorem embedding_weight {E : IntermediateField D.B L}
    [Algebra.IsAlgebraic D.B E] (f : E →ₐ[D.B] Ω) {x : E} (hx : x ≠ 0) :
    q (f x) = D.w v (x : L) := by
  refine le_antisymm ?_ (D.lower_embedding v q mul add extendsB f hx)
  have bound := D.lower_embedding v q mul add extendsB f (inv_ne_zero hx)
  have fx : f x ≠ 0 := (map_ne_zero f).mpr hx
  have eq := mul (f x) (f x)⁻¹ fx (inv_ne_zero fx)
  rw [mul_inv_cancel₀ fx,show q 1 = 0 by simpa using extendsB 1] at eq
  rw [IntermediateField.coe_inv,D.w_inv,map_inv₀] at bound
  linarith

include mul add extendsB in
/-- Lemma 3.1, third assertion. In fact any extension agreeing on B has
the same value at every conjugate, in every field containing that root. -/
theorem conjugate_weight {z : L} (hz : IsAlgebraic D.B z) (hn : z ≠ 0)
    {x : Ω} (he : Polynomial.aeval x (minpoly D.B z) = 0) :
    q x = D.w v z := by
  let E := IntermediateField.adjoin D.B ({z} : Set L)
  let p := IntermediateField.adjoin.powerBasis hz.isIntegral
  let _ : Algebra.IsAlgebraic D.B E := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have ht : Polynomial.aeval x (minpoly D.B p.gen) = 0 := by
    rw [← minpoly.algHom_eq E.val E.val.injective]
    exact he
  have hgen : p.gen ≠ 0 := fun h => hn (congrArg E.val h)
  have hm := D.embedding_weight v q mul add extendsB (p.lift x ht) hgen
  rw [PowerBasis.lift_gen] at hm
  exact hm

end Conjugates

end Data
end Crossings.Gap

