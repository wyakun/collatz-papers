module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Two external statements. Each is a proposition, with no proof or instance.
The applications below take the relevant proposition as an explicit argument. -/

@[expose] public section
noncomputable section
namespace Crossings.External
open Filter
abbrev Place := Option Nat.Primes
def localAbs : Place → ℚ → ℝ
  | none, q => |(q : ℝ)|
  | some p, q => (padicNorm p.val q : ℝ)

variable {n : ℕ}
abbrev Forms (n : ℕ) := Place → Fin n → Fin n → ℚ
def evalForm (a : Fin n → ℚ) (x : Fin n → ℤ) : ℚ := ∑ i, a i * (x i : ℚ)
def localProduct (S : Finset Place) (L : Forms n) (x : Fin n → ℤ) : ℝ :=
  ∏ v ∈ S, ∏ j, localAbs v (evalForm (L v j) x)

def supHeight (x : Fin n → ℤ) : ℝ :=
  (Finset.univ.sup fun i => (x i).natAbs : ℕ)

/-- Rational forms in Bilu, Astérisque 317 (2008), Theorem 2.3, p. 4.
A nonzero rational normal specifies a proper hyperplane. Any proper
rational subspace can be enlarged to one. Infinity is included. -/
def Schlickewei : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S : Finset Place), none ∈ S → ∀ L : Forms n,
    (∀ v ∈ S, LinearIndependent ℚ (L v)) →
    ∀ δ : ℝ, 0 < δ → ∃ A : Finset (Fin n → ℚ), ∀ x : Fin n → ℤ,
      0 < supHeight x → localProduct S L x < supHeight x ^ (-δ) →
        ∃ a ∈ A, a ≠ 0 ∧ evalForm a x = 0

/-- The exponential saving in Lemma 2.1 contradicts rational independence
along the *same* ultrafilter. This step includes the choice of exponent. -/
theorem no_exponential_saving (input : Schlickewei) (hn : 2 ≤ n)
    (U : Ultrafilter ℕ) (S : Finset Place) (hi : none ∈ S) (L : Forms n)
    (hl : ∀ v ∈ S, LinearIndependent ℚ (L v)) (x : ℕ → Fin n → ℤ)
    (free : ∀ a : Fin n → ℚ, a ≠ 0 → ¬ ∀ᶠ j in (U : Filter ℕ), evalForm a (x j) = 0)
    (H : ℕ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ᶠ j in (U : Filter ℕ), 0 < H j ∧ 0 < supHeight (x j) ∧
      Real.log (supHeight (x j)) ≤ C * H j) :
    ¬ ∀ᶠ j in (U : Filter ℕ), localProduct S L (x j) ≤ Real.exp (-c * H j) := by
  intro small
  let δ := c / (2*C)
  have hd : 0 < δ := div_pos hc (by linarith)
  obtain ⟨A, ha⟩ := input n hn S hi L hl δ hd
  let Z := fun a : Fin n → ℚ => {j | a ≠ 0 ∧ evalForm a (x j) = 0}
  have hmem : (⋃ a ∈ (A : Set (Fin n → ℚ)), Z a) ∈ U := by
    change ∀ᶠ j in (U : Filter ℕ), j ∈ ⋃ a ∈ (A : Set (Fin n → ℚ)), Z a
    filter_upwards [bounds, small] with j hj hs
    have h : localProduct S L (x j) < supHeight (x j) ^ (-δ) := by
      rw [Real.rpow_def_of_pos hj.2.1]
      refine hs.trans_lt (Real.exp_lt_exp.mpr ?_)
      have he : C * H j * δ = c * H j / 2 := by unfold δ; field_simp
      linarith [mul_le_mul_of_nonneg_right hj.2.2 hd.le, mul_pos hc hj.1]
    obtain ⟨a, hA, he⟩ := ha (x j) hj.2.1 h
    exact Set.mem_biUnion hA he
  obtain ⟨a, _, hz⟩ := (Ultrafilter.finite_biUnion_mem_iff A.finite_toSet).mp hmem
  change ∀ᶠ j in (U : Filter ℕ), a ≠ 0 ∧ evalForm a (x j) = 0 at hz
  exact free a hz.exists.choose_spec.1 (hz.mono fun _ h => h.2)

/-- Mannaa and Coquand, J. Log. Anal. 5 (2013), Theorem 1.9.
Separability is tested over the fraction field. The base field may be
in any universe, including the algebraic closures used in Lemma 3.2. -/
def NewtonPuiseux (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : Prop :=
  ∀ f : Polynomial (PowerSeries K), f.Monic → 0 < f.natDegree →
    (f.map (algebraMap _ (FractionRing (PowerSeries K)))).Separable →
    ∃ m : ℕ, ∃ hm : m ≠ 0, (f.map (PowerSeries.expand m hm).toRingHom).Splits

/-- The cited theorem concerns nonconstant polynomials. The constant
case of the uniform splitting assertion is proved here. -/
theorem NewtonPuiseux.split_monic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (input : NewtonPuiseux K) (f : Polynomial (PowerSeries K)) (hf : f.Monic)
    (hs : (f.map (algebraMap _ (FractionRing (PowerSeries K)))).Separable) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, (f.map (PowerSeries.expand m hm).toRingHom).Splits := by
  rcases Nat.eq_zero_or_pos f.natDegree with h|h
  · refine ⟨1,one_ne_zero,?_⟩
    rw [Polynomial.eq_one_of_monic_natDegree_zero hf h, Polynomial.map_one]
    exact Polynomial.Splits.one
  · exact input f hf h hs

/-- A common ramification index and a list of all branches, with multiplicity. -/
theorem simultaneous_branches {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (input : NewtonPuiseux K) (f : Polynomial (PowerSeries K)) (hf : f.Monic)
    (hs : (f.map (algebraMap _ (FractionRing (PowerSeries K)))).Separable) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ r : Multiset (PowerSeries K),
      f.map (PowerSeries.expand m hm).toRingHom =
        (r.map fun u => Polynomial.X - Polynomial.C u).prod := by
  obtain ⟨m, hm, h⟩ := input.split_monic f hf hs
  obtain ⟨r, hr⟩ := Polynomial.splits_iff_exists_multiset.mp h
  refine ⟨m, hm, r, ?_⟩
  simpa only [(hf.map (PowerSeries.expand m hm).toRingHom).leadingCoeff,
    map_one, one_mul] using hr

end Crossings.External
