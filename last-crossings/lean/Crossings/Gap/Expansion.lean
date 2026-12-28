module
public import Crossings.Gap.BasisSwitch

/-! Unique expansion of integral elements of the base field, indexed
by the full vector of place weights. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Submodule

/-- Realized weight vectors only. The public coordinate maps will be extended
by zero to the entire vector space. -/
def vectors : Set (V → ℝ) := {a | ∃ g ∈ D.G, D.vec g = a}

def representative (a : D.vectors) : Lˣ := Classical.choose a.property

theorem rep_mem (a : D.vectors) : D.representative a ∈ D.G :=
  (Classical.choose_spec a.property).1

theorem rep_vec (a : D.vectors) : D.vec (D.representative a) = a.val :=
  (Classical.choose_spec a.property).2

theorem rep_independent : LinearIndependent K (fun a => (D.representative a : L)) := by
  refine D.vec_independent D.representative D.rep_mem ?_
  intro a b h
  exact Subtype.ext ((D.rep_vec a).symm.trans (h.trans (D.rep_vec b)))

def productSpan : Submodule K L := span K (range (fun a => (D.representative a : L)))

theorem rep_product (a : D.vectors) : (D.representative a : L) ∈ D.products :=
  ⟨_,D.rep_mem a,rfl⟩

theorem product_smul {g : Lˣ} (hg : g ∈ D.G) :
    ∃ c : K, (g:L) = c • (D.representative ⟨D.vec g,g,hg,rfl⟩ : L) := by
  let a : D.vectors := ⟨D.vec g,g,hg,rfl⟩
  exact D.quotient_small hg (D.rep_mem a) (congrFun (D.rep_vec a).symm)

theorem span_products : D.productSpan = span K D.products := by
  refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
  · rintro _ ⟨a,rfl⟩
    exact D.rep_product a
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨c,he⟩ := D.product_smul hg
  rw [he]
  exact D.productSpan.smul_mem c (subset_span (mem_range_self _))

def vecIncl : D.vectors ↪ (V → ℝ) := ⟨Subtype.val,Subtype.val_injective⟩

/-- Fixed representatives for every realized vector, extended by zero. -/
def term : (V → ℝ) → L :=
  Function.extend D.vecIncl (fun j => (D.representative j : L)) (fun _ => 0)

theorem term_rep (j : D.vectors) : D.term (D.vecIncl j) = (D.representative j : L) :=
  D.vecIncl.injective.extend_apply _ _ _

def coeffsLinear : D.productSpan →ₗ[K] (V → ℝ) →₀ K :=
  (Finsupp.lmapDomain K K D.vecIncl).comp D.rep_independent.repr

open Classical in
/-- Coordinates on B ∩ O. Outside this ring we use the zero function. -/
def coeffs (x : L) : (V → ℝ) →₀ K :=
  if h : x ∈ D.productSpan then D.coeffsLinear ⟨x,h⟩ else 0

variable {x y : L} {a : V → ℝ}

theorem mem_productSpan (hxB : x ∈ D.B) (hxO : x ∈ D.O) : x ∈ D.productSpan := by
  rw [D.span_products]
  exact D.base_iff.mp ⟨hxB,hxO⟩

theorem coeffs_of_mem (hx : x ∈ D.productSpan) : D.coeffs x = D.coeffsLinear ⟨x,hx⟩ := by
  rw [coeffs,dite_eq_left hx]

theorem coeffs_emb (hx : x ∈ D.productSpan) :
    D.coeffs x = Finsupp.embDomain D.vecIncl (D.rep_independent.repr ⟨x,hx⟩) := by
  rw [D.coeffs_of_mem hx,Finsupp.embDomain_eq_mapDomain]
  rfl

theorem coeffs_coe (x : D.productSpan) : D.coeffs x = D.coeffsLinear x := D.coeffs_of_mem x.property

theorem coeffs_add (hxB : x ∈ D.B) (hxO : x ∈ D.O) (hyB : y ∈ D.B) (hyO : y ∈ D.O) :
    D.coeffs (x+y) = D.coeffs x + D.coeffs y := by
  have hx := D.mem_productSpan hxB hxO
  have hy := D.mem_productSpan hyB hyO
  have h := map_add D.coeffsLinear (⟨x,hx⟩ : D.productSpan) ⟨y,hy⟩
  rw [← D.coeffs_coe,← D.coeffs_coe,← D.coeffs_coe] at h
  exact h

theorem coeffs_sub (hxB : x ∈ D.B) (hxO : x ∈ D.O) (hyB : y ∈ D.B) (hyO : y ∈ D.O) :
    D.coeffs (x-y) = D.coeffs x - D.coeffs y := by
  have hx := D.mem_productSpan hxB hxO
  have hy := D.mem_productSpan hyB hyO
  have h := map_sub D.coeffsLinear (⟨x,hx⟩ : D.productSpan) ⟨y,hy⟩
  rw [← D.coeffs_coe,← D.coeffs_coe,← D.coeffs_coe] at h
  exact h

theorem coeffs_smul (hxB : x ∈ D.B) (hxO : x ∈ D.O) (c : K) :
    D.coeffs (c • x) = c • D.coeffs x := by
  have hx := D.mem_productSpan hxB hxO
  have h := map_smul D.coeffsLinear c (⟨x,hx⟩ : D.productSpan)
  rw [← D.coeffs_coe,← D.coeffs_coe] at h
  exact h

@[simp] theorem coeffs_zero : D.coeffs 0 = 0 := by
  rw [D.coeffs_of_mem D.productSpan.zero_mem]
  exact map_zero D.coeffsLinear

theorem sum_coeffs (hxB : x ∈ D.B) (hxO : x ∈ D.O) :
    (D.coeffs x).sum (fun a c => c • D.term a) = x := by
  have hx := D.mem_productSpan hxB hxO
  rw [D.coeffs_emb hx,Finsupp.sum_embDomain]
  simp only [D.term_rep]
  exact D.rep_independent.linearCombination_repr _

theorem coeffs_ne (h : D.coeffs x a ≠ 0) :
    ∃ hx : x ∈ D.productSpan, ∃ j, D.vecIncl j = a ∧ D.rep_independent.repr ⟨x,hx⟩ j ≠ 0 := by
  classical
  by_cases hx : x ∈ D.productSpan
  · refine ⟨hx,?_⟩
    have hm := Finsupp.mem_support_iff.mpr h
    rw [D.coeffs_emb hx,Finsupp.support_embDomain] at hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨j,rfl,Finsupp.mem_support_iff.mp hj⟩
  exact (h (by simp [coeffs,hx])).elim

theorem term_product (h : D.coeffs x a ≠ 0) : D.term a ∈ D.products := by
  obtain ⟨_,j,rfl,_⟩ := D.coeffs_ne h
  rw [D.term_rep]
  exact D.rep_product j

theorem term_ne_zero (h : D.coeffs x a ≠ 0) : D.term a ≠ 0 := by
  obtain ⟨g,_,he⟩ := D.term_product h
  rw [← he]
  exact g.ne_zero

theorem w_term (h : D.coeffs x a ≠ 0) (v : V) : D.w v (D.term a) = a v := by
  obtain ⟨_,j,rfl,_⟩ := D.coeffs_ne h
  rw [D.term_rep]
  exact congrFun (D.rep_vec j) v

theorem w_coeffs_le (h : D.coeffs x a ≠ 0) (v : V) : D.w v x ≤ a v := by
  obtain ⟨hx,j,rfl,hj⟩ := D.coeffs_ne h
  have ho := (D.base_iff.mpr (D.span_products ▸ hx)).2
  rw [← D.w_term h,D.term_rep]
  exact D.combination_weight D.rep_independent D.rep_product ho
    (D.rep_independent.repr ⟨x,hx⟩) (D.rep_independent.linearCombination_repr _) v hj

theorem coeffs_unit {g : Lˣ} (hg : g ∈ D.G) : (D.coeffs (g : L)).support = {D.vec g} := by
  let a : D.vectors := ⟨D.vec g,g,hg,rfl⟩
  let z := (D.representative a:L)
  obtain ⟨c,(he : (g:L) = c • z)⟩ := D.product_smul hg
  have hc : c ≠ 0 := by
    rintro rfl
    simp at he
  have hzB := D.unit_mem (D.rep_mem a)
  have hzO := D.units _ (D.rep_mem a)
  have hz := D.mem_productSpan hzB hzO
  rw [he,D.coeffs_smul hzB hzO,D.coeffs_emb hz,
    D.rep_independent.repr_eq_single a _ rfl,Finsupp.embDomain_single,
    Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.support_single _ hc]
  rfl

theorem coeffs_eq_zero (hxB : x ∈ D.B) (hxO : x ∈ D.O) : D.coeffs x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ D.coeffs_zero⟩
  have he := D.sum_coeffs hxB hxO
  rw [h,Finsupp.sum_zero_index] at he
  exact he.symm

theorem coeffs_injective (hxB : x ∈ D.B) (hxO : x ∈ D.O) (hyB : y ∈ D.B) (hyO : y ∈ D.O)
    (h : D.coeffs x = D.coeffs y) : x = y := by
  rw [← D.sum_coeffs hxB hxO,h,D.sum_coeffs hyB hyO]

theorem w_coeffs_min (hxB : x ∈ D.B) (hxO : x ∈ D.O) (hx : x ≠ 0) (v : V) :
    ∃ a ∈ (D.coeffs x).support, D.w v x = a v := by
  have hn := Finsupp.support_nonempty_iff.mpr ((D.coeffs_eq_zero hxB hxO).not.mpr hx)
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image _ (fun a => a v) hn
  refine ⟨a,ha, le_antisymm (D.w_coeffs_le (Finsupp.mem_support_iff.mp ha) v) ?_⟩
  have he := D.sum_coeffs hxB hxO
  rw [Finsupp.sum] at he
  rw [← he]
  refine D.w_sum _ _ _ ?_ (he.symm ▸ hx)
  intro b hb _
  have hc := Finsupp.mem_support_iff.mp hb
  rw [D.w_smul _ hc,D.w_term hc]
  exact hm _ hb

end Data
end Crossings.Gap

