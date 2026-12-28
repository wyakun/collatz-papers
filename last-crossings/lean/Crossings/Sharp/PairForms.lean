module
public import Crossings.Sharp.PairIsolation

/-! The inverse prefix coordinates of the periodic tail are the linear
forms C + rᵢ Xᵢ and Xᵢ. Any chosen set of at most two of these forms can
be made zero, keeping all remaining forms nonzero. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp.Pair
open Finset MvPolynomial
open scoped Classical

variable {I E : Type*} [Field E] {F : Subfield E} {r : I → F} {x : Option I → E}

def forms (r : I → F) (x : Option I → E) : I ⊕ I → E :=
  Sum.elim (fun i => x none + (r i).val * x (some i)) (fun i => x (some i))

def linear (r : I → F) : I ⊕ I → MvPolynomial (Option I) F :=
  Sum.elim (fun i => X none + C (r i) * X (some i)) (fun i => X (some i))

theorem eval_linear (r : I → F) (x : Option I → E) (i : I ⊕ I) :
    aeval x (linear r i) = forms r x i := by
  cases i <;> simp only [linear, forms, Sum.elim_inl, Sum.elim_inr, map_add,
    map_mul, aeval_X, aeval_C]
  rfl

theorem forms_ne (r : I → F) (ai : AlgebraicIndependent F x) (i : I ⊕ I) :
    forms r x i ≠ 0 := by
  intro h
  have z := ai.eq_zero_of_aeval_eq_zero (linear r i) ((eval_linear r x i).trans h)
  rcases i with i | i
  · let y : Option I → E := fun j => j.elim 1 (fun _ => 0)
    have e := eval_linear r y (.inl i)
    simp [z, forms, y] at e
  · let y : Option I → E := fun _ => 1
    have e := eval_linear r y (.inr i)
    simp [z, forms, y] at e

/-- The common intercept can stay fixed except when both forms of
the same index are selected. In that case take the intercept zero. -/
theorem zeros (hr : ∀ i, r i ≠ 0) (ai : AlgebraicIndependent F x)
    (t : Finset (I ⊕ I)) (ht : t.card ≤ 2) :
    ∃ y : Option I → E, ∀ j, forms r y j = 0 ↔ j ∈ t := by
  have nz (i) : (r i).val ≠ 0 := fun e => hr i (Subtype.ext e)
  by_cases both : ∃ i, Sum.inl i ∈ t ∧ Sum.inr i ∈ t
  · obtain ⟨i,hi,hj⟩ := both
    have sub : ({Sum.inl i, Sum.inr i} : Finset (I ⊕ I)) ⊆ t := by
      intro j h
      rcases mem_insert.mp h with rfl | h
      · exact hi
      · rw [mem_singleton.mp h]
        exact hj
    have eq := eq_of_subset_of_card_le sub (by simpa using ht)
    refine ⟨fun j => j.elim 0 (fun l => if l = i then 0 else 1),?_⟩
    rw [← eq]
    rintro (l | l) <;> by_cases hl : l = i <;> simp [forms,hl,nz]
  have c : x none ≠ 0 := ai.ne_zero none
  let y (j : Option I) := j.elim (x none) fun i =>
    if Sum.inr i ∈ t then 0 else if Sum.inl i ∈ t then -x none / (r i).val else x (some i)
  refine ⟨y,?_⟩
  rintro (i | i)
  · by_cases hi : Sum.inr i ∈ t
    · have hj : Sum.inl i ∉ t := fun h => both ⟨i,h,hi⟩
      simp [forms,y,hi,hj,c]
    by_cases hj : Sum.inl i ∈ t
    · simp [forms,y,hi,hj,mul_div_cancel₀ _ (nz i)]
    · have e : x none + (r i).val * x (some i) ≠ 0 := forms_ne r ai (.inl i)
      simp [forms,y,hi,hj,e]
  · by_cases hi : Sum.inr i ∈ t
    · simp [forms,y,hi]
    by_cases hj : Sum.inl i ∈ t
    · simp [forms,y,hi,hj,div_ne_zero (neg_ne_zero.mpr c) (nz i)]
    · simp [forms,y,hi,hj,ai.ne_zero]

variable [Fintype I]

/-- Any relation at the independent input holds after every substitution
of the intercept and slopes, including at the zero sets above. -/
theorem specialize {α : Type*} (ai : AlgebraicIndependent F x) (s : Finset α)
    (c : α → F) (a : α → I ⊕ I → ℕ)
    (h : (∑ b ∈ s, (c b).val * ∏ j, forms r x j ^ a b j) = 0) (y : Option I → E) :
    (∑ b ∈ s, (c b).val * ∏ j, forms r y j ^ a b j) = 0 := by
  let f := ∑ b ∈ s, C (c b) * ∏ j, linear r j ^ a b j
  have ev (z : Option I → E) :
      aeval z f = ∑ b ∈ s, (c b).val * ∏ j, forms r z j ^ a b j := by
    simp only [f, map_sum, map_mul, aeval_C, map_prod, map_pow, eval_linear]
    rfl
  have zero := ai.eq_zero_of_aeval_eq_zero f ((ev x).trans h)
  rw [← ev y, zero, map_zero]

end Crossings.Sharp.Pair
