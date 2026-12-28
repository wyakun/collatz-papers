module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite linear algebra used in §§3–4 of Last Crossings. -/
public section
namespace Crossings
open Set Submodule

section Pivots
variable {K : Type*} [Field K] {ι Ω : Type*} [LinearOrder ι] [Fintype ι]

/-- Lemma 3.1. Row eliminations with distinct ordered leading coordinates.
The columns need not be ordered outside the pivots. -/
theorem pivot_independence (rows : ι → Ω → K) (p : ι → Ω)
    (diag : ∀ i, rows i (p i) ≠ 0)
    (tri : ∀ i j, j < i → rows i (p j) = 0) :
    LinearIndependent K rows := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hi
  let S := Finset.univ.filter fun j => a j ≠ 0
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := S.min' hS
  have hj : a j ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have ht := congrFun ha (p j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at ht
  · exact mul_ne_zero hj (diag j) ht
  · intro l hl hlj
    by_cases h : a l = 0
    · rw [h, zero_mul]
    have hle : j ≤ l := Finset.min'_le S l (Finset.mem_filter.mpr ⟨hl,h⟩)
    rw [tri l j (lt_of_le_of_ne hle (Ne.symm hlj)), mul_zero]
end Pivots

section Traces
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Lemma 3.2. A bounded trace box gives a finite-dimensional span.
The coordinate map only needs to be injective on the ambient field. -/
theorem finite_span_of_coordinates {ι : Type*} (u : ι → V)
    (T : V →ₗ[K] W) (hinj : Function.Injective T)
    (box : Submodule K W) [FiniteDimensional K box]
    (hbox : ∀ i, T (u i) ∈ box) :
    FiniteDimensional K (span K (range u)) := by
  let U := span K (range u)
  have hle : U ≤ box.comap T := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hbox i
  let f : U →ₗ[K] box :=
    (T.comp U.subtype).codRestrict box fun x => hle x.property
  apply FiniteDimensional.of_injective f
  intro x y h
  exact Subtype.ext (hinj (congrArg Subtype.val h))

/-- Vanishing of a nonnegative denominator cost bounded by
twice discriminant costs that can be made arbitrarily small. -/
theorem vanishing_cost (e : ℝ) (he : 0 ≤ e)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, d < ε ∧ e ≤ 2*d) : e = 0 := by
  by_contra hne
  obtain ⟨d, hd, h'⟩ := h (e/2) (half_pos (lt_of_le_of_ne he (Ne.symm hne)))
  linarith
end Traces

section Exchange
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem span_shift (x y : V) (s : Set V)
    (h : x - y ∈ span K s) :
    span K (insert x s) ≤ span K (insert y s) := by
  refine span_le.mpr ?_
  rintro z (rfl | hz)
  · have he := span_mono (Set.subset_insert y s) h
    have hy : y ∈ span K (insert y s) := subset_span (Set.mem_insert y s)
    change z ∈ span K (insert y s)
    simpa only [sub_add_cancel] using (span K (insert y s)).add_mem he hy
  · exact subset_span (Set.mem_insert_of_mem _ hz)

/-- Proposition 4.3. The strict valuation filtration is a submodule P.
No independence between all original errors, or triangular form, is required. -/
theorem error_exchange (P : Submodule K V) (Y Z : V) (s : ι → V)
    (hs : LinearIndependent K s) (hh : ∀ i, s i ∈ P) (hy : Y ∉ P)
    (hd : Z - Y ∈ span K (range s)) :
    LinearIndependent K (fun o : Option ι => o.casesOn' Y s) ∧
    LinearIndependent K (fun o : Option ι => o.casesOn' Z s) ∧
    span K (insert Y (range s)) = span K (insert Z (range s)) := by
  have le : span K (range s) ≤ P := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hh i
  have hz : Z ∉ P := by
    intro h
    apply hy
    simpa only [sub_sub_cancel] using P.sub_mem h (le hd)
  have hdy : Y - Z ∈ span K (range s) := by
    simpa using (span K (range s)).neg_mem hd
  exact ⟨hs.option (fun h => hy (le h)), hs.option (fun h => hz (le h)),
    le_antisymm (span_shift Y Z _ hdy) (span_shift Z Y _ hd)⟩
end Exchange
section Splitting
variable {L : Type*} [Field L]

/-- In §3.2, after differentiating a cleared power-basis expansion,
the second multiplication by the discriminant suffices. This is the
ring calculation, with D defined on the ambient field. -/
theorem discriminant_clear (R : Subring L) (D : L → L)
    (hD : ∀ a b, D (a*b) = D a * b + a * D b)
    (d y : L) (hd : d ∈ R) (hdd : D d ∈ R) (hy : y ∈ R)
    (h : d * D (d*y) ∈ R) : d^2 * D y ∈ R := by
  have h1 := R.sub_mem h (R.mul_mem hd (R.mul_mem hdd hy))
  rw [hD d y] at h1
  convert h1 using 1
  ring

/-- Theorem 4.1. Combine the two sets of place bounds to recover the
rational at an interior cut. A imposes the 3-adic and outside bounds,
B the 2-adic and real bounds. -/
theorem intermediate_cut (A B : Subring L) (x z P Q u v : L)
    (hx : x ≠ 0) (ht : P + x*Q = u + x*z*v)
    (hp : P/x ∈ A) (hu : u/x ∈ A) (hz : z*v ∈ B) (hq : Q ∈ B) :
    ∃ r ∈ (A ⊓ B : Subring L), P = u + x*r ∧ Q = z*v - r := by
  have he : (P-u)/x = z*v-Q := by
    rw [div_eq_iff hx]
    calc
      P-u = (P+x*Q) - (u+x*Q) := by ring
      _ = (z*v-Q)*x := by rw [ht]; ring
  have ha : (P-u)/x ∈ A := by rw [sub_div]; exact A.sub_mem hp hu
  have hb : (P-u)/x ∈ B := by rw [he]; exact B.sub_mem hz hq
  refine ⟨(P-u)/x, ⟨ha,hb⟩, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hx]
    ring
  · rw [he]
    ring
end Splitting
end Crossings
