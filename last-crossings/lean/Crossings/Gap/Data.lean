module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.RingTheory.Algebraic.Integral

/-! Basic arithmetic data from §2 and the start of §3. There are no
extension, trace, differential or gap hypotheses in this structure. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap

open Set
/-- Scaled places, the ring of integral elements, and the group of bounded
products. Values at zero are represented by zero, so the valuation rules
are stated on nonzero elements only. -/
structure Data (K L V : Type) [Field K] [Field L] [Algebra K L] where
  O : Subalgebra K L
  G : Subgroup Lˣ
  B : IntermediateField K L
  w : V → L → ℝ
  e : L → ℝ
  generate : B = IntermediateField.adjoin K {x : L | ∃ g ∈ G, (g : L) = x}
  w_zero : ∀ v, w v 0 = 0
  w_mul : ∀ v x y, x ≠ 0 → y ≠ 0 → w v (x*y) = w v x + w v y
  w_add : ∀ v x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (w v x) (w v y) ≤ w v (x+y)
  w_const : ∀ v a, w v (algebraMap K L a) = 0
  summable : ∀ x, Summable (fun v => w v x)
  e_nonneg : ∀ x, 0 ≤ e x
  e_mul : ∀ x y, e (x*y) ≤ e x + e y
  e_eq_zero : ∀ x, e x = 0 ↔ x ∈ O
  e_inv : ∀ x ∈ O, e x⁻¹ = -(∑' v, w v x)
  integral : ∀ x : L, IsIntegral O x → x ∈ O
  small : ∀ x ∈ O, (∀ v, 0 ≤ w v x) → x ∈ Set.range (algebraMap K L)
  closed : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L)
  units : ∀ g ∈ G, (g : L) ∈ O
  divisible : ∀ g ∈ G, ∀ n : ℕ, n ≠ 0 →
    ∃ u ∈ G, ∀ v, n * w v (u : L) = w v (g : L)
  independent : ∀ (I : Type) [Fintype I] (g : I → Lˣ), (∀ i, g i ∈ G) →
    Function.Injective (fun i v => w v (g i : L)) →
      LinearIndependent K (fun i => (g i : L))
  basis_bound : ∀ (I : Type) [Fintype I] (x : I → L), (∀ i, x i ∈ O) →
    ∀ b : V → Finset I, (∀ v, LinearIndepOn K x (b v : Set I)) →
      (∀ v, Submodule.span K (x '' (b v : Set I)) = Submodule.span K (range x)) →
      ∑' v, ∑ i ∈ b v, w v (x i) ≤ 0

end Crossings.Gap
