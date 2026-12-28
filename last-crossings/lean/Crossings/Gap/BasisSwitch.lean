module
public import Crossings.Gap.Integral
public import Crossings.Algebra

/-! The cost of replacing one basis vector at one place. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Submodule
variable {I : Type} [Fintype I]

theorem basis_switch (v : V) (x y : I → L) (hx : ∀ i, x i ∈ D.O) (hy : ∀ i, y i ∈ D.O)
    (ix : LinearIndependent K x) (iy : LinearIndependent K y)
    (sp : span K (range x) = span K (range y)) :
    ∑ i, D.w v (y i) - ∑ i, D.w v (x i) ≤ ∑ i, D.e (x i)⁻¹ := by
  classical
  let f : Bool × I → L := fun j => if j.1 then y j.2 else x j.2
  let e : Bool → I ↪ Bool × I := fun t => ⟨fun i => (t,i),
    fun _ _ h => congrArg Prod.snd h⟩
  let s : Bool → Finset (Bool × I) := fun t => Finset.univ.map (e t)
  have hs (t : Bool) : (s t : Set (Bool × I)) = range (e t) := by
    unfold s
    rw [Finset.coe_map,Finset.coe_univ,image_univ]
  have hf : span K (range f) = span K (range x) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
    · rintro _ ⟨⟨t,i⟩,rfl⟩
      cases t
      · exact subset_span (mem_range_self i)
      · rw [sp]; exact subset_span (mem_range_self i)
    rintro _ ⟨i,rfl⟩
    exact ⟨(false,i),rfl⟩
  have ind (t : Bool) : LinearIndepOn K f (s t) := by
    rw [hs,linearIndepOn_range_iff (e t).injective]
    cases t
    · exact ix
    · exact iy
  have spanning (t : Bool) : span K (f '' (s t : Set (Bool × I))) = span K (range f) := by
    rw [hs,← range_comp,hf]
    cases t
    · rfl
    · exact sp.symm
  let c := fun u : V => s (decide (u = v))
  have bound := D.basis_bound _ f (fun ⟨t,i⟩ => by cases t; exact hx i; exact hy i) c
    (fun u => ind _) (fun u => spanning _)
  let w := ∑ i, D.w v (y i) - ∑ i, D.w v (x i)
  have hcost : HasSum (fun u => ∑ i, D.w u (x i)) (∑ i, -D.e (x i)⁻¹) := by
    refine hasSum_sum (f := fun i u => D.w u (x i)) ?_
    intro i _
    rw [D.e_inv _ (hx i),neg_neg]
    exact (D.summable _).hasSum
  have hall : HasSum (fun u => ∑ i ∈ c u, D.w u (f i)) (w + ∑ i, -D.e (x i)⁻¹) := by
    refine ((hasSum_ite_eq v w).add hcost).congr_fun ?_
    intro u
    by_cases he : u = v
    · subst u
      simp [c,s,f,e,w]
    · simp [c,s,f,e,he]
  rw [hall.tsum_eq,Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonpos] at bound
  exact bound

omit [Fintype I] [Field L] in
theorem cases_range (Y : L) (s : I → L) :
    range (fun o : Option I => o.casesOn' Y s) = insert Y (range s) := by
  ext x
  constructor
  · rintro ⟨(_|i),rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨i,rfl⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨none,rfl⟩
  · exact ⟨some i,rfl⟩

/-- Replace just the first member, keeping the other columns. -/
theorem exchange_weight (v : V) {Y Z : L} {s : I → L}
    (hY : Y ∈ D.O) (hZ : Z ∈ D.O) (hs : ∀ i, s i ∈ D.O)
    (iY : LinearIndependent K (fun o : Option I => o.casesOn' Y s))
    (iZ : LinearIndependent K (fun o : Option I => o.casesOn' Z s))
    (sp : span K (insert Y (range s)) = span K (insert Z (range s))) :
    D.w v Z - D.w v Y ≤ D.e Y⁻¹ + ∑ i, D.e (s i)⁻¹ := by
  have h := D.basis_switch v _ _
    (by rintro (_|i); exact hY; exact hs i)
    (by rintro (_|i); exact hZ; exact hs i)
    iY iZ (by rw [cases_range,cases_range,sp])
  simpa only [Fintype.sum_option,Option.casesOn',add_sub_add_right_eq_sub] using h

theorem product_cost {x : L} (hx : x ∈ D.products) :
    x ∈ D.O ∧ D.e x⁻¹ = 0 := by
  obtain ⟨g,hg,rfl⟩ := hx
  exact ⟨D.units _ hg, (D.e_eq_zero _).mpr (by simpa using D.units _ (D.G.inv_mem hg))⟩

/-- In a linear combination of independent bounded products, a nonzero
coefficient forces a lower bound on the corresponding product weight.
The usual ultrametric inequality gives the opposite bound on the minimum. -/
theorem combination_weight {J : Type} {z : J → L} (hi : LinearIndependent K z)
    (hu : ∀ j, z j ∈ D.products) {x : L} (hx : x ∈ D.O)
    (c : J →₀ K) (he : c.sum (fun a b => b • z a) = x)
    (v : V) {a : J} (ha : c a ≠ 0) : D.w v x ≤ D.w v (z a) := by
  classical
  let t := c.support.erase a
  let s : t → L := fun j => z j
  let P := span K (range s)
  let Y := c a • z a
  have hn : Y ∉ P := by
    unfold Y
    rw [P.smul_mem_iff ha]
    have sp : range s = z '' (t : Set J) := by
      change range (z ∘ (Subtype.val : t → J)) = _
      rw [range_comp,Subtype.range_coe]
    unfold P
    rw [sp]
    exact hi.notMem_span_image (s := (t : Set J)) (x := a) (Finset.notMem_erase _ _)
  have diff : x-Y ∈ P := by
    rw [← he,Finsupp.sum]
    change ∑ j ∈ c.support, c j • z j - c a • z a ∈ P
    rw [← Finset.sum_erase_eq_sub (Finsupp.mem_support_iff.mpr ha)]
    exact P.sum_mem (fun j hj => P.smul_mem _ (subset_span ⟨⟨j,hj⟩,rfl⟩))
  have indep : LinearIndependent K s := hi.comp (Subtype.val : t → J) Subtype.val_injective
  obtain ⟨iY,ix,sp⟩ := Crossings.error_exchange P Y x s indep
    (fun j => subset_span (mem_range_self j)) hn diff
  have hY : Y ∈ D.O := D.O.toSubmodule.smul_mem _ (D.product_cost (hu a)).1
  have weight (w : V) : D.w w Y = D.w w (z a) := D.w_smul w ha _
  have cost : D.e Y⁻¹ = 0 := by
    rw [D.e_inv _ hY]
    simp only [weight]
    rw [← D.e_inv _ (D.product_cost (hu a)).1,(D.product_cost (hu a)).2]
  have bound := D.exchange_weight (s := s) v hY hx
    (fun i => (D.product_cost (hu i.val)).1) iY ix sp
  have hs (j : t) : D.e (s j)⁻¹ = 0 := (D.product_cost (hu j.val)).2
  simpa only [weight,cost,hs,Finset.sum_const_zero,zero_add,sub_nonpos] using bound

end Data
end Crossings.Gap

