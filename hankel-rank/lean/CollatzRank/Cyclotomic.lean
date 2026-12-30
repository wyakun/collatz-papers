module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.FieldTheory.Minpoly.Finite

/-! Torsion in a finite rational algebra. We record the actual cyclotomic
orders, so that the estimate can be evaluated without constructing the algebra.
The algebra need not be a field. -/

@[expose] public section
namespace CollatzRank
open Polynomial Finset
noncomputable section

/-- The cost of a finite list of distinct cyclotomic factors. -/
def Orders (D : Finset ℕ) (d : ℕ) : Prop :=
  (∀ n ∈ D, 0 < n) ∧ ∑ n ∈ D, n.totient ≤ d

theorem Orders.pos {D : Finset ℕ} {d : ℕ} (h : Orders D d) : 0 < D.lcm id :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun n hn => (h.1 n hn).ne')

theorem Orders.mono {D : Finset ℕ} {d e : ℕ} (h : Orders D d) (he : d ≤ e) :
    Orders D e := ⟨h.1,h.2.trans he⟩

/-- Extract the factors of a rational divisor of a binomial, without
multiplicities and retaining their indices. -/
theorem cyclotomic_cover {F : ℚ[X]} {p : ℕ} (hp : 0 < p) (hf : F ≠ 0)
    (h : F ∣ X^p - 1) :
    ∃ D : Finset ℕ, Orders D F.natDegree ∧ (∀ i ∈ D, i ∣ p) ∧
      (∀ i, i ∈ D ↔ i ∣ p ∧ cyclotomic i ℚ ∣ F) ∧
      F ∣ ∏ i ∈ D, cyclotomic i ℚ := by
  classical
  let f (i : ℕ) := cyclotomic i ℚ
  let D := p.divisors.filter (fun i => f i ∣ F)
  let E := p.divisors.filter (fun i => ¬ f i ∣ F)
  have hd : ∏ i ∈ D, f i ∣ F := by
    refine prod_dvd_of_coprime ?_ (fun i hi => (mem_filter.mp hi).2)
    intro a _ b _ hab
    exact cyclotomic.isCoprime_rat hab
  have hD : Orders D F.natDegree := by
    refine ⟨fun i hi => Nat.pos_of_mem_divisors (mem_filter.mp hi).1, ?_⟩
    have hw := natDegree_le_of_dvd hd hf
    rw [natDegree_prod D f (fun i _ => cyclotomic_ne_zero i ℚ)] at hw
    simpa only [f, natDegree_cyclotomic] using hw
  have hc : IsCoprime (∏ j ∈ E, f j) F := by
    apply IsCoprime.prod_left
    intro j hj
    obtain ⟨hj',hnd⟩ := mem_filter.mp hj
    exact (cyclotomic.irreducible_rat (Nat.pos_of_mem_divisors hj')).coprime_iff_not_dvd.mpr hnd
  have he : (∏ j ∈ D, f j) * (∏ j ∈ E, f j) = X^p - 1 := by
    exact (prod_filter_mul_prod_filter_not p.divisors (fun i => f i ∣ F) f).trans
      (prod_cyclotomic_eq_X_pow_sub_one hp ℚ)
  rw [← he] at h
  refine ⟨D,hD,fun i hi => Nat.dvd_of_mem_divisors (mem_filter.mp hi).1,
    fun i => ?_,hc.symm.dvd_of_dvd_mul_right h⟩
  simp only [D, f, mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hp.ne'⟩,h.2⟩⟩

/-- The lcm of the indices is an exponent. -/
theorem cyclotomic_orders {F : ℚ[X]} {p : ℕ} (hp : 0 < p) (hf : F ≠ 0)
    (h : F ∣ X^p - 1) :
    ∃ D : Finset ℕ, Orders D F.natDegree ∧ F ∣ X^(D.lcm id) - 1 := by
  obtain ⟨D,hD,_,_,hd⟩ := cyclotomic_cover hp hf h
  refine ⟨D,hD,hd.trans ?_⟩
  rw [← prod_cyclotomic_eq_X_pow_sub_one hD.pos ℚ]
  apply prod_dvd_prod_of_subset
  intro i hi
  exact Nat.mem_divisors.mpr ⟨dvd_lcm hi,hD.pos.ne'⟩

theorem torsion_orders {A : Type*} [CommRing A] [Algebra ℚ A] [Module.Finite ℚ A]
    {v : A} {p : ℕ} (hp : 0 < p) (hv : v^p = 1) :
    ∃ D : Finset ℕ, Orders D (Module.finrank ℚ A) ∧ v^(D.lcm id) = 1 := by
  have hmin : minpoly ℚ v ∣ X^p - 1 := minpoly.dvd ℚ v (by simp [hv])
  obtain ⟨D,hD,hd⟩ := cyclotomic_orders hp
    (minpoly.ne_zero (IsIntegral.of_finite ℚ v)) hmin
  refine ⟨D,hD.mono (minpoly.natDegree_le v), ?_⟩
  have hz : aeval v (X^(D.lcm id) - 1 : ℚ[X]) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,map_mul,minpoly.aeval,zero_mul]
  simpa only [map_sub,map_pow,aeval_X,map_one,sub_eq_zero] using hz

/-- If a power of the shift is a nonzero scalar, raise it to dimension
and divide by its determinant. This gives a torsion element over ℚ. -/
theorem scalar_orders {F : ℚ[X]} {p : ℕ} {c : ℚ}
    (hf : F ≠ 0) (hp : 0 < p) (hc : c ≠ 0) (h : F ∣ X^p - C c) :
    ∃ (D : Finset ℕ) (b : ℚ), Orders D F.natDegree ∧ b ≠ 0 ∧
      F ∣ X^(F.natDegree * D.lcm id) - C b := by
  let _ := (AdjoinRoot.powerBasis hf).finite
  let r := AdjoinRoot.root F
  let a := algebraMap ℚ (AdjoinRoot F)
  have hm : Module.finrank ℚ (AdjoinRoot F) = F.natDegree :=
    (AdjoinRoot.powerBasis hf).finrank
  have hr : r^p = a c := by
    have he := AdjoinRoot.mk_eq_zero.mpr h
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at he
    exact he
  let δ := Algebra.norm ℚ r
  have he : δ^p = c^F.natDegree := by
    dsimp only [δ]
    rw [← map_pow,hr]
    change Algebra.norm ℚ (algebraMap ℚ (AdjoinRoot F) c) = _
    rw [Algebra.norm_algebraMap,hm]
  have hδ : δ ≠ 0 := by
    intro hz
    exact pow_ne_zero F.natDegree hc (he.symm.trans (by rw [hz,zero_pow hp.ne']))
  let v := r^F.natDegree * a δ⁻¹
  have hv : v^p = 1 := by
    rw [show v = r^F.natDegree * a δ⁻¹ from rfl,mul_pow,← pow_mul,
      Nat.mul_comm,pow_mul,hr,← map_pow,← map_pow,← map_mul,← he,
      inv_pow,mul_inv_cancel₀ (pow_ne_zero p hδ),map_one]
  obtain ⟨D,hD,hv'⟩ := torsion_orders hp hv
  rw [hm] at hD
  refine ⟨D,δ^(D.lcm id),hD,pow_ne_zero _ hδ,AdjoinRoot.mk_eq_zero.mp ?_⟩
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero]
  change r^(F.natDegree * D.lcm id) = a (δ^(D.lcm id))
  calc
    _ = (v * a δ)^(D.lcm id) := by
      rw [pow_mul,show v * a δ = r^F.natDegree by
        unfold v
        rw [mul_assoc,← map_mul,inv_mul_cancel₀ hδ,map_one,mul_one]]
    _ = _ := by rw [mul_pow,hv',one_mul,map_pow]

end
end CollatzRank
