module
public import Crossings.Orbit.States

/-! Independence from one finite place. This argument uses the strict
minimum on a finite support, without the subspace theorem. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Arithmetic Submodule
open scoped Classical

variable {U : Ultrafilter ℕ} {ι : Type*} (s : Scale U)

/-- In a finite relation, isolate the term of least weight. Every nonzero
vector in the span of the remaining terms has strictly larger weight. -/
theorem li_of_weight (X : ι → s.L) (hn : ∀ i, X i ≠ 0)
    (hi : Function.Injective (fun i => s.w v2 (X i))) : LinearIndependent s.K X := by
  by_contra bad
  obtain ⟨t,c,e,i,hit,hci⟩ := not_linearIndependent_iff.mp bad
  let u := t.filter (fun j => c j ≠ 0)
  have h : ∑ j ∈ u, c j • X j = 0 := by
    rw [← e]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j hj hj'
    have z : c j = 0 := by_contra fun nz => hj' (Finset.mem_filter.mpr ⟨hj,nz⟩)
    rw [z,zero_smul]
  obtain ⟨a,ha,least⟩ := u.exists_min_image (fun i => s.w v2 (X i))
    ⟨i,Finset.mem_filter.mpr ⟨hit,hci⟩⟩
  have ca : c a ≠ 0 := (Finset.mem_filter.mp ha).2
  let v := u.erase a
  have mem : X a ∈ span s.K (X '' (v : Set ι)) := by
    apply (Submodule.smul_mem_iff _ ca).mp
    have eq : c a • X a = -(∑ j ∈ v, c j • X j) :=
      eq_neg_of_add_eq_zero_left ((u.add_sum_erase (fun j => c j • X j) ha).trans h)
    rw [eq]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (subset_span (Set.mem_image_of_mem _ hj)))
  rcases v.eq_empty_or_nonempty with hv | hv
  · exact hn a (by simpa [hv] using mem)
  obtain ⟨b,hb,hb'⟩ := v.exists_min_image (fun i => s.w v2 (X i)) hv
  have le : s.w v2 (X b) ≤ s.w v2 (X a) :=
    s.w_span v2 _ _ (by rintro _ ⟨j,hj,rfl⟩; exact hb' j hj) _ mem (hn a)
  exact (Finset.mem_erase.mp hb).1 (hi (le.antisymm (least b (Finset.mem_erase.mp hb).2)))

theorem weight_prod (v : External.Place) (t : Finset ι) (f : ι → s.L)
    (hn : ∀ i ∈ t, f i ≠ 0) :
    s.w v (∏ i ∈ t, f i) = ∑ i ∈ t, s.w v (f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have g := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      s.w_mul _ (hn i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr g),ih g]

/-- Distinct exponent vectors give distinct weights, including for an
infinite family since each monomial has finite support. -/
theorem ai_of_weight (X : ι → s.L) (hn : ∀ i, X i ≠ 0)
    (hi : LinearIndependent ℚ (fun i => s.w v2 (X i))) : AlgebraicIndependent s.K X := by
  rw [ai_iff]
  apply li_of_weight s
  · intro m
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i)
  intro m n e
  let t := m.support ∪ n.support
  have wt (f : ι →₀ ℕ) (hf : f.support ⊆ t) :
      s.w v2 (f.prod (fun i k => X i ^ k)) =
        ∑ i ∈ t, (f i : ℚ) • s.w v2 (X i) := by
    unfold Finsupp.prod
    rw [weight_prod s _ _ _ (fun i _ => pow_ne_zero _ (hn i))]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
      (Finset.sum_subset hf (f := fun i => (f i : ℚ) • s.w v2 (X i)) ?_)
    · rw [s.w_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    · intro i _ h
      rw [Finsupp.notMem_support_iff.mp h,Nat.cast_zero,zero_smul]
  have eq := (wt m Finset.subset_union_left).symm.trans
    (e.trans (wt n Finset.subset_union_right))
  ext i
  by_cases h : i ∈ t
  · exact_mod_cast linearIndependent_iff'ₛ.mp hi t
      (fun i => (m i : ℚ)) (fun i => (n i : ℚ)) eq i h
  have hm : i ∉ m.support := fun a => h (Finset.mem_union_left _ a)
  have hn' : i ∉ n.support := fun a => h (Finset.mem_union_right _ a)
  exact (Finsupp.notMem_support_iff.mp hm).trans (Finsupp.notMem_support_iff.mp hn').symm

end Crossings.Sharp
