module
public import Crossings.Sharp.PairForms

/-! Three-term inverse-prefix tests of arbitrary degree. Removing
the common powers at the isolating coordinates leaves exactly one
nonzero term after specialization. The support is taken after
collecting equal monomials, so repetitions and cancellation in the
original list of terms are allowed. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp.Pair
open Finset
open scoped Classical

variable {I E : Type*} [Fintype I] [Field E] {F : Subfield E}
  {x : Option I → E} {r : I → F}

/-- No nontrivial relation with at most three distinct exponent vectors. -/
theorem sparse_ne_zero (hr : ∀ i, r i ≠ 0) (ai : AlgebraicIndependent F x)
    {s : Finset (I ⊕ I → ℕ)} (hs : s.Nonempty) (hc : s.card ≤ 3)
    (c : (I ⊕ I → ℕ) → F) (hn : ∀ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, (c b).val * ∏ j, forms r x j ^ b j) ≠ 0 := by
  obtain ⟨t,ht,a,ha,hmin,hsep⟩ := isolate hs hc
  let m (i : I ⊕ I) := if i ∈ t then a i else 0
  let d (b : I ⊕ I → ℕ) (i : I ⊕ I) := b i - m i
  have fac (b) (hb : b ∈ s) (i : I ⊕ I) : m i + d b i = b i := by
    refine Nat.add_sub_of_le ?_
    by_cases hi : i ∈ t
    · simpa [m,hi] using hmin b hb i hi
    · simp [m,hi]
  intro eq
  have cancel : (∑ b ∈ s, (c b).val * ∏ j, forms r x j ^ d b j) = 0 := by
    have hnz : (∏ j, forms r x j ^ m j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (forms_ne r ai j)
    apply (mul_left_cancel₀ hnz)
    rw [mul_zero, ← eq, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_left_comm, ← prod_mul_distrib]
    simp only [← pow_add, fac b hb]
  obtain ⟨y,hy⟩ := zeros hr ai t ht
  have ev := specialize ai s c d cancel y
  have other (b) (hb : b ∈ s) (ne : b ≠ a) :
      (c b).val * ∏ j, forms r y j ^ d b j = 0 := by
    obtain ⟨i,hi,lt⟩ := hsep b hb ne
    have pos : 0 < d b i := by simpa [d,m,hi] using lt
    rw [prod_eq_zero (mem_univ i) (by rw [(hy i).mpr hi, zero_pow pos.ne']), mul_zero]
  rw [sum_eq_single_of_mem a ha other] at ev
  refine mul_ne_zero (show (c a).val ≠ 0 from fun e => hn a ha (Subtype.ext e))
    (prod_ne_zero_iff.mpr fun j _ => ?_) ev
  by_cases hj : j ∈ t
  · simp [d,m,hj]
  · exact pow_ne_zero _ (mt (hy j).mp hj)

section Slots
variable {J : Type*} [Fintype J] {d M : ℕ}

/-- The exponent vector of a frozen row of variable occurrences. -/
def powers (v : Fin d → Option J) (i : J) : ℕ := (univ.filter fun j => v j = some i).card

theorem product_powers (v : Fin d → Option J) (Y : J → E) :
    ∏ j, (v j).elim 1 Y = ∏ i, Y i ^ powers v i := by
  simpa [Fintype.prod_option, prod_const, powers] using
    (prod_fiberwise' univ v (fun o => o.elim 1 Y)).symm

/-- Collect the like terms once, uniformly in the evaluation point. -/
theorem collect (c : Fin M → F) (v : Fin M → Fin d → Option J) :
    ∃ (s : Finset (J → ℕ)) (g : (J → ℕ) → F), s.card ≤ M ∧ (∀ a ∈ s, g a ≠ 0) ∧
      ∀ Y : J → E, (∑ i, (c i).val * ∏ j, (v i j).elim 1 Y) =
        ∑ a ∈ s, (g a).val * ∏ j, Y j ^ a j := by
  let p (i) := powers (v i)
  let u := univ.image p
  let g (a : J → ℕ) := ∑ i with p i = a, c i
  let s := u.filter fun a => g a ≠ 0
  refine ⟨s,g,(card_filter_le _ _).trans (card_image_le.trans (by simp)),
    fun a ha => (mem_filter.mp ha).2,?_⟩
  intro Y
  rw [sum_subset (show s ⊆ u from filter_subset _ _) (by
    intro a ha n
    have z : g a = 0 := by simpa [s,ha] using n
    simp [z])]
  have hp : ∀ i ∈ (univ : Finset (Fin M)), p i ∈ u := fun _ => mem_image_of_mem p
  rw [← sum_fiberwise_of_maps_to hp]
  refine sum_congr rfl fun a _ => ?_
  change _ = F.subtype (∑ i with p i = a, c i) * _
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [product_powers, ← (mem_filter.mp hi).2]
  rfl

/-- A vanishing test of at most three terms at the linear forms must
vanish at every observation tuple. This includes every fixed slot count d. -/
theorem three_terms (hr : ∀ i, r i ≠ 0) (ai : AlgebraicIndependent F x)
    (hM : M ≤ 3) (c : Fin M → F) (v : Fin M → Fin d → Option (I ⊕ I))
    (eq : (∑ i, (c i).val * ∏ j, (v i j).elim 1 (forms r x)) = 0)
    (Z : I ⊕ I → E) : (∑ i, (c i).val * ∏ j, (v i j).elim 1 Z) = 0 := by
  obtain ⟨s,g,card,nz,e⟩ := collect c v
  rw [e] at eq ⊢
  have empty : s = ∅ := by
    by_contra h
    exact sparse_ne_zero hr ai (nonempty_iff_ne_empty.mpr h) (card.trans hM) g nz eq
  rw [empty,sum_empty]

end Slots
end Crossings.Sharp.Pair
