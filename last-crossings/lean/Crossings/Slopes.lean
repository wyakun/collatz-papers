module
public import Crossings.Horizontal
public import Crossings.Monomials
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-! From the unit basis inequality and the two-adic weights of horizontal
monomials to countability after adjoining a countable parameter field. -/
@[expose] public section
noncomputable section
namespace Crossings
open Set MvPolynomial
variable {T K L V : Type*} [Field K] [Field L] [Algebra K L] [Fintype V]

/-- Evaluation on the standard monomial basis. -/
def powerValue (K : Type*) [Field K] [Algebra K L] (x : T → L) (m : T →₀ ℕ) : L :=
  aeval x (basisMonomials T K m)

def rationalExponents (m : T →₀ ℕ) : T →₀ ℚ :=
  m.mapRange (Nat.cast : ℕ → ℚ) (by simp)

/-- Slope monomials have zero outside cost. At two their values are
linear combinations of the dates in units of log 2. Exhibiting this
data for the sequence fields is an arithmetic step in the article. -/
structure SlopeData (K : Type*) [Field K] [Algebra K L]
    (w : V → L → ℝ) (two : V) (q : T → ℝ) (x : T → L) : Prop where
  basis : ∀ I : Set T, ∀ s : Finset L, (s : Set L) ⊆
    range (powerValue K (fun i : I => x i)) → BasisBound K w s
  unit : ∀ I : Set T, ∀ a : I →₀ ℕ,
    let z := powerValue K (fun i : I => x i) a
    z ≠ 0 ∧ (∑ v, w v z) = 0 ∧
      w two z = Finsupp.linearCombination ℚ (fun i : I => q i) (rationalExponents a)

variable {w : V → L → ℝ} {two : V} {q : T → ℝ} {x : T → L}

theorem SlopeData.on_independent_dates (d : SlopeData K w two q x)
    (I : Set T) (hI : LinearIndepOn ℚ q I) :
    AlgebraicIndependent K (fun i : I => x i) := by
  classical
  let y := fun i : I => x i
  let z := powerValue K y
  have li : LinearIndependent ℚ (fun i : I => q i) := hI
  have inj : Function.Injective (fun a => w two (z a)) := by
    intro a b e
    have h := li.finsuppLinearCombination_injective
      (((d.unit I a).2.2.symm.trans e).trans (d.unit I b).2.2)
    ext i
    have t := DFunLike.congr_fun h i
    simpa [rationalExponents] using t
  have independent : LinearIndependent K z := by
    apply linearIndependent_iff_finset_linearIndependent.mpr
    intro s
    let A := s.image z
    have sub : (A : Set L) ⊆ range z := by
      intro b hb
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
      exact mem_range_self _
    have nz (b) (hb : b ∈ A) : b ≠ 0 ∧ (∑ v, w v b) = 0 := by
      obtain ⟨a,rfl⟩ := sub hb
      exact ⟨(d.unit I a).1, (d.unit I a).2.1⟩
    have sep (u) (hu : u ∈ A) (v) (hv : v ∈ A)
        (eq : ∀ j, w j u = w j v) : u = v := by
      obtain ⟨a,rfl⟩ := sub hu
      obtain ⟨b,rfl⟩ := sub hv
      exact congrArg z (inj (eq two))
    have h := monomial_independence (d.basis I A sub)
      (fun b hb => (nz b hb).1) (fun b hb => (nz b hb).2) sep
    let f : s → A := fun a => ⟨z a,Finset.mem_image_of_mem _ a.property⟩
    have finj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (inj (congrArg (fun u : A => w two u.val) hab))
    exact (show LinearIndependent K (fun u : A => u.val) from h).comp f finj
  let b := basisMonomials I K
  let F := (aeval (R := K) y).toLinearMap
  have e : b.constr K z = F := b.constr_eq K fun _ => rfl
  have h : Function.Injective (b.constr K z) := b.injective_constr_of_linearIndependent independent
  rw [e] at h
  exact algebraicIndependent_iff_injective_aeval.mpr h

theorem SlopeData.exceptional (d : SlopeData K w two q x)
    (inj : Function.Injective q) {P : Set L} (hp : P.Countable)
    (n : ℕ) (v : Fin n → T) :
    {t | IsAlgebraic (Algebra.adjoin (IntermediateField.adjoin K P)
      (range (x ∘ v))) (x t)}.Countable :=
  horizontal_after_prefix K hp q inj x d.on_independent_dates n v

end Crossings
