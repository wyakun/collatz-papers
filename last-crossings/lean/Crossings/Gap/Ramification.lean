module
public import Crossings.External
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.Perfect

/-! Ramification of Laurent series fields by Newton–Puiseux. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap.Series
open Polynomial Function
open scoped nonZeroDivisors
variable {k : Type} [Field k]

private theorem scale_mul (p q : k[X]) (s : k) :
    (p*q).scaleRoots s = p.scaleRoots s * q.scaleRoots s := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  exact mul_scaleRoots' _ _ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (leadingCoeff_ne_zero.mpr hq))

theorem scale_separable [CharZero k] {p : k[X]} (hp : p.Separable) {s : k} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable := by
  rw [PerfectField.separable_iff_squarefree] at hp ⊢
  intro q hq
  have h : q.scaleRoots s⁻¹ * q.scaleRoots s⁻¹ ∣ p := by
    obtain ⟨r,hr⟩ := hq
    refine ⟨r.scaleRoots s⁻¹,?_⟩
    rw [← scale_mul,← scale_mul,← hr,← scaleRoots_mul,mul_inv_cancel₀ hs,scaleRoots_one]
  have hu := hp _ h
  rw [isUnit_iff_degree_eq_zero,degree_scaleRoots] at hu
  exact isUnit_iff_degree_eq_zero.mpr hu

theorem single_zpow (i j : ℤ) (a : k) :
    HahnSeries.single i a ^ j = HahnSeries.single (j*i) (a^j) := by
  rcases j with j|j
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc,zpow_negSucc,HahnSeries.single_pow,HahnSeries.inv_single]
    congr 2
    simp [Int.negSucc_eq]
    ring

private theorem expand_injective (m : ℕ) (hm : m ≠ 0) :
    Injective (PowerSeries.expand (R := k) m hm) := by
  intro x y h
  ext i
  rw [← PowerSeries.coeff_expand_mul m hm x i,h,PowerSeries.coeff_expand_mul]

/-- Substitution T ↦ Tᵐ in the Laurent series field, built by localization. -/
theorem ramify (m : ℕ) (hm : m ≠ 0) :
    ∃ e : LaurentSeries k →+* LaurentSeries k,
      (∀ x : PowerSeries k, e (algebraMap _ _ x) =
        algebraMap _ _ (PowerSeries.expand m hm x)) ∧
      ∀ (i : ℤ) (a : k), e (HahnSeries.single i a) = HahnSeries.single ((m:ℤ)*i) a := by
  let R := PowerSeries k
  let S := LaurentSeries k
  let f := (algebraMap R S).comp (PowerSeries.expand (R := k) m hm).toRingHom
  have hf : Injective f := (IsFractionRing.injective R S).comp (expand_injective m hm)
  have u (x : R⁰) : IsUnit (f x.val) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff f hf).mpr (nonZeroDivisors.ne_zero x.property))
  let e : S →+* S := IsLocalization.lift u
  have he (x : PowerSeries k) : e (algebraMap R S x) =
      algebraMap R S (PowerSeries.expand m hm x) := IsLocalization.lift_eq u _
  refine ⟨e,he,?_⟩
  intro i a
  have hX : e (HahnSeries.single 1 1) = HahnSeries.single (m:ℤ) 1 := by
    have eq := he PowerSeries.X
    unfold R S at eq
    simpa [LaurentSeries.coe_algebraMap,PowerSeries.expand_X,HahnSeries.ofPowerSeries_X,
      HahnSeries.single_pow,nsmul_eq_mul] using eq
  have hC : e (HahnSeries.single 0 a) = HahnSeries.single 0 a := by
    have eq := he (PowerSeries.C a)
    unfold R S at eq
    simpa [LaurentSeries.coe_algebraMap,PowerSeries.expand_C,HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply] using eq
  have eq : HahnSeries.single i a =
      HahnSeries.single 0 a * (HahnSeries.single (1:ℤ) (1:k))^i := by
    rw [single_zpow, HahnSeries.single_mul_single]
    simp
  rw [eq,map_mul,map_zpow₀,hX,hC,single_zpow,HahnSeries.single_mul_single]
  simp [mul_comm]

scoped instance instCharZero [CharZero k] : CharZero (LaurentSeries k) :=
  charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective

/-- A separable monic polynomial over Laurent series splits after a
single ramification. Its coefficients may have poles before rescaling. -/
theorem ramified_splitting [CharZero k] [IsAlgClosed k]
    (np : Crossings.External.NewtonPuiseux k)
    (p : Polynomial (LaurentSeries k)) (hp : p.Monic) (hs : p.Separable) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ e : LaurentSeries k →+* LaurentSeries k,
      (∀ (i : ℤ) (a : k), e (HahnSeries.single i a) = HahnSeries.single ((m:ℤ)*i) a) ∧
      (p.map e).Splits := by
  let R := PowerSeries k
  let L := LaurentSeries k
  let f := algebraMap R L
  let c := IsLocalization.commonDenom R⁰ p.support p.coeff
  let t := f c.val
  have ht : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr
    (nonZeroDivisors.ne_zero c.property)
  obtain ⟨q,(hq : q.map f = p.scaleRoots t)⟩ :=
    IsLocalization.scaleRoots_commonDenom_mem_lifts R⁰ p ⟨1,by rw [hp.leadingCoeff,map_one]⟩
  have qm : q.Monic := monic_of_injective (IsFractionRing.injective R L)
    (hq.symm ▸ (monic_scaleRoots_iff t).mpr hp)
  have sep : (q.map (algebraMap R (FractionRing R))).Separable := by
    let α := IsLocalization.algEquiv R⁰ (FractionRing R) L
    rw [← separable_map α.toRingEquiv.toRingHom, map_map]
    have h : α.toRingEquiv.toRingHom.comp (algebraMap R (FractionRing R)) = f :=
      RingHom.ext fun x => α.commutes x
    rw [h,hq]
    exact scale_separable hs ht
  obtain ⟨m,hm,hsp⟩ := np.split_monic _ qm sep
  obtain ⟨e,he,es⟩ := ramify (k := k) m hm
  refine ⟨m,hm,e,es,?_⟩
  have split := hsp.map f
  have eq : f.comp (PowerSeries.expand (R := k) m hm).toRingHom = e.comp f :=
    RingHom.ext fun x => (he x).symm
  rw [map_map,eq,← map_map,hq,map_scaleRoots _ _ _ (by rw [hp.leadingCoeff,map_one]; exact one_ne_zero)]
    at split
  have back := split.scaleRoots (e t)⁻¹
  rw [← scaleRoots_mul,mul_inv_cancel₀ ((map_ne_zero e).mpr ht),scaleRoots_one] at back
  exact back

end Crossings.Gap.Series
