module

public import CollatzRank.SequenceFilter
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Basic

/-! Primitive integral annihilators and the common factor in the determinant identity.
Only the normalized rational sequence is translated. The other sequence is filtered at 0. -/

@[expose] public section
namespace CollatzRank
open Polynomial
open scoped nonZeroDivisors
noncomputable section

def ratPoly (P : ℤ[X]) : ℚ[X] := P.map (Int.castRingHom ℚ)

@[simp] theorem ratPoly_ne {P : ℤ[X]} : ratPoly P ≠ 0 ↔ P ≠ 0 :=
  Polynomial.map_ne_zero_iff Int.cast_injective

@[simp] theorem ratPoly_degree (P : ℤ[X]) : (ratPoly P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective _

@[simp] theorem ratPoly_coeff (P : ℤ[X]) (j : ℕ) : (ratPoly P).coeff j = (P.coeff j:ℚ) :=
  coeff_map _ _

@[simp] theorem ratPoly_mul (P Q : ℤ[X]) :
    ratPoly (P*Q) = ratPoly P * ratPoly Q := Polynomial.map_mul _

@[simp] theorem ratPoly_X_pow (ν : ℕ) : ratPoly (X^ν) = X^ν := by simp [ratPoly]

theorem ratPoly_ofFn {n : ℕ} (c : Fin n → ℤ) :
    ratPoly (ofFn n c) = ofFn n (fun j => (c j:ℚ)) := by
  ext i
  by_cases hi : i < n
  · simp [hi]
  · simp [le_of_not_gt hi]

theorem least_integer_filter {u : ℕ → ℚ} {q : ℚ[X]} (hq : q ≠ 0) (h : act q u = 0) :
    ∃ P : ℤ[X], P.IsPrimitive ∧ LeastFilter u (ratPoly P) := by
  obtain ⟨p, hp⟩ := least_filter_exists hq h
  let T := IsLocalization.integerNormalization ℤ⁰ p
  have hn : T ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp.nonzero
  have ht : (T.content:ℚ) ≠ 0 := by
    exact_mod_cast (mt content_eq_zero_iff.mp hn)
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  have hb' : (b:ℚ) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ht' : C (T.content:ℚ)*ratPoly T.primPart = C (b:ℚ)*p := by
    change ratPoly T = b • p at he
    rw [← Int.cast_smul_eq_zsmul ℚ, Polynomial.smul_eq_C_mul] at he
    conv_lhs at he => rw [T.eq_C_content_mul_primPart, ratPoly_mul]
    simpa only [ratPoly, Polynomial.map_C, Int.coe_castRingHom] using he
  have hd : ratPoly T.primPart ∣ p := by
    apply (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb')).dvd_mul_left.mp
    rw [← ht']
    exact dvd_mul_left _ _
  have hd' : p ∣ ratPoly T.primPart := by
    apply (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ht)).dvd_mul_left.mp
    rw [ht']
    exact dvd_mul_left _ _
  refine ⟨T.primPart, T.isPrimitive_primPart, (ratPoly_ne.mpr T.primPart_ne_zero), ?_,
     fun z hz => hd.trans (hp.divides z hz)⟩
  obtain ⟨a,ha⟩ := hd'
  rw [ha, mul_comm, act_mul, hp.kills, map_zero]

theorem LeastFilter.positive_degree {u : ℕ → ℚ} {p : ℚ[X]} (h : LeastFilter u p)
    (hu : u 0 ≠ 0) : 0 < p.natDegree := by
  by_contra! he
  have hz := act_unique h.nonzero h.kills (by intro i hi; omega)
  exact hu (congrFun hz 0)

/-- Extract the common factor with nonvanishing constant term. Null roots account
for the discarded prefix of length ν and do not require a separate simplicity assumption. -/
theorem common_filters {y A : ℕ → ℚ} {P : ℤ[X]} (hp : LeastFilter y (ratPoly P))
    (hA : act (ratPoly P) A = 0) (hpos : ∀ i ≤ P.natDegree, A i ≠ 0) :
    ∃ (ν : ℕ) (F G : ℤ[X]), P = F*G ∧ ν+F.natDegree ≤ P.natDegree ∧
      0 < F.natDegree ∧ F.coeff 0 ≠ 0 ∧
      LeastFilter (fun i => A (ν+i)) (ratPoly F) ∧ LeastFilter (act (ratPoly G) y) (ratPoly F) := by
  obtain ⟨B,hB,hmin⟩ := least_integer_filter hp.nonzero hA
  have hdiv : B ∣ P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast B P hB).mpr (hmin.divides _ hA)
  have hB₀ := ratPoly_ne.mp hmin.nonzero
  have hP₀ := ratPoly_ne.mp hp.nonzero
  obtain ⟨F,hf,hfc⟩ := B.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hB₀ 0
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hfc
  let ν := rootMultiplicity 0 B
  change B = X^ν * F at hf
  have hF₀ : F ≠ 0 := by intro h; rw [h, mul_zero] at hf; contradiction
  have hdeg := natDegree_le_of_dvd hdiv hP₀
  have hdegB : B.natDegree = ν + F.natDegree := by
    rw [hf, natDegree_mul (by simp) hF₀, natDegree_X_pow]
  have hsum := hdegB.symm.trans_le hdeg
  have hl := hmin.remove (show ratPoly B = ratPoly F * X^ν by rw [hf, ratPoly_mul,
    ratPoly_X_pow, mul_comm])
  have he : act (X^ν) A = fun t => A (ν+t) := by ext t; rw [act_X_pow, add_comm]
  rw [he] at hl
  obtain ⟨G,hg⟩ : F ∣ P := (show F ∣ B by rw [hf]; exact dvd_mul_left _ _).trans hdiv
  have hpos' := hl.positive_degree (hpos (ν+0) (by omega))
  rw [ratPoly_degree] at hpos'
  exact ⟨ν,F,G,hg,hsum,hpos',hfc,hl,hp.remove (by rw [hg, ratPoly_mul])⟩

end
end CollatzRank
