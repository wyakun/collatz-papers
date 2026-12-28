module
public import Crossings.Gap.Expansion
public import Crossings.Gap.TraceBounds

/-! Separation of algebraic elements from sums of products with distinct
negative weights at a second place, the final contradiction of §5.1. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open IntermediateField

theorem coeffs_sum {I : Type} (s : Finset I) (f : I → L)
    (hB : ∀ i ∈ s, f i ∈ D.B) (hO : ∀ i ∈ s, f i ∈ D.O) :
    D.coeffs (∑ i ∈ s, f i) = ∑ i ∈ s, D.coeffs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hB' : ∀ j ∈ s, f j ∈ D.B := fun j hj => hB _ (Finset.mem_insert_of_mem hj)
    have hO' : ∀ j ∈ s, f j ∈ D.O := fun j hj => hO _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      D.coeffs_add (hB i (Finset.mem_insert_self ..)) (hO i (Finset.mem_insert_self ..))
        (D.B.sum_mem hB') (D.O.sum_mem hO'),ih hB' hO']

theorem coeffs_products {I : Type} [Fintype I] (g : I → Lˣ) (hg : ∀ i, g i ∈ D.G)
    (c : I → K) (hc : ∀ i, c i ≠ 0) (h : Injective (D.vec ∘ g)) (i : I) :
    D.coeffs (∑ j, c j • (g j:L)) (D.vec (g i)) ≠ 0 := by
  classical
  rw [D.coeffs_sum _ _ (fun j _ => D.B.smul_mem (D.unit_mem (hg j)))
    (fun j _ => D.O.smul_mem (D.units _ (hg j)) _),Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [D.coeffs_smul (D.unit_mem (hg i)) (D.units _ (hg i)),Finsupp.smul_apply,smul_eq_mul]
    refine mul_ne_zero (hc i) (Finsupp.mem_support_iff.mp ?_)
    rw [D.coeffs_unit (hg i)]
    exact Finset.mem_singleton_self _
  intro j _ hn
  rw [D.coeffs_smul (D.unit_mem (hg j)) (D.units _ (hg j)),Finsupp.smul_apply]
  have hz : D.coeffs (g j:L) (D.vec (g i)) = 0 := by
    rw [← Finsupp.notMem_support_iff,D.coeffs_unit (hg j),Finset.mem_singleton]
    exact fun he => hn (h he.symm)
  rw [hz,smul_zero]

/-- Send b and the approximation error to the base by one and the same
trace average. Nonzero projected errors have weight at least that of
the original error simultaneously at every place. -/
theorem project_approximation [CharZero K] {b f : L} (hb : IsAlgebraic D.B b)
    (ho : b ∈ D.O) (hf : f ∈ D.B) (hfo : f ∈ D.O) :
    ∃ y ∈ D.B, y ∈ D.O ∧ (∀ v, 0 ≤ D.w v b → 0 ≤ D.w v y) ∧
      (y-f ≠ 0 → b-f ≠ 0 ∧ ∀ w, D.w w (b-f) ≤ D.w w (y-f)) := by
  let E := IntermediateField.adjoin D.B ({b}:Set L)
  let _ : FiniteDimensional D.B E := IntermediateField.adjoin.finiteDimensional hb.isIntegral
  let x : E := AdjoinSimple.gen D.B b
  let t : D.B := ⟨f,hf⟩
  let y := meanTrace D.B E x
  obtain ⟨hy,hw⟩ := D.meanTrace_control (F := D.B) (E := E) (z := x) hb ho
  refine ⟨y,y.property,hy,?_,?_⟩
  · intro v hv
    by_cases he : (y:L) = 0
    · rw [he,D.w_zero]
    exact hv.trans (hw he v)
  let z := x - algebraMap D.B E t
  have he : (z:L) = b-f := rfl
  have hproj : algebraMap D.B L (meanTrace D.B E z) = (y:L)-f := by
    unfold z
    rw [map_sub,meanTrace_algebraMap,map_sub]
    rfl
  intro hn
  have hz : algebraMap D.B L (meanTrace D.B E z) ≠ 0 := by rw [hproj]; exact hn
  have ne : z ≠ 0 := fun h => hz (by rw [h,map_zero,map_zero])
  refine ⟨fun h => ne (Subtype.ext (he.trans h)),?_⟩
  have alg : IsAlgebraic D.B (z:L) := hb.sub (isAlgebraic_algebraMap t)
  have bound := (D.meanTrace_control (F := D.B) (E := E) (z := z) alg (D.O.sub_mem ho hfo)).2 hz
  rwa [hproj,he] at bound

/-- A sum of products with distinct negative v-weights cannot approximate
b more closely at w than even one of its nonzero terms. -/
theorem no_approximation [CharZero K] (v w : V) {b : L}
    (hb : IsAlgebraic D.B b) (ho : b ∈ D.O) (hv : 0 ≤ D.w v b)
    {I : Type} [Fintype I] [Nonempty I] (g : I → Lˣ) (hg : ∀ i, g i ∈ D.G)
    (c : I → K) (hc : ∀ i, c i ≠ 0)
    (sep : Function.Injective (fun i => D.w v (g i : L)))
    (neg : ∀ i, D.w v (g i : L) < 0)
    (strict : ∃ i, let z := b - ∑ j, c j • (g j : L)
                   z = 0 ∨ D.w w (g i : L) < D.w w z) : False := by
  let f := ∑ j, c j • (g j : L)
  have hf : f ∈ D.B := D.B.sum_mem (fun i _ => D.B.smul_mem (D.unit_mem (hg i)))
  have hfo : f ∈ D.O := D.O.sum_mem (fun i _ => D.O.smul_mem (D.units _ (hg i)) _)
  obtain ⟨y,hy,hyo,hv',he⟩ := D.project_approximation hb ho hf hfo
  obtain ⟨i,hi⟩ := strict
  have inj : Injective (D.vec ∘ g) := fun _ _ eq => sep (congrFun eq v)
  let a := D.vec (g i)
  have hz : D.coeffs y a = 0 := by
    by_contra hn
    exact (neg i).not_ge ((hv' v hv).trans (D.w_coeffs_le hn v))
  have hn : D.coeffs (y-f) a ≠ 0 := by
    rw [D.coeffs_sub hy hyo hf hfo,Finsupp.sub_apply,hz,zero_sub,neg_ne_zero]
    exact D.coeffs_products g hg c hc inj i
  have ne : y-f ≠ 0 := fun h => hn (by simp [h])
  obtain ⟨nz,bound⟩ := he ne
  exact (hi.resolve_left nz).not_ge ((bound w).trans (D.w_coeffs_le hn w))

end Data
end Crossings.Gap

