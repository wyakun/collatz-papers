module
public import Crossings.Gap.Expansion

/-! The one-column exchange estimate for short errors. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Submodule

/-- Valuation filtration with zero handled separately. -/
def above (v : V) (r : ℝ) : Submodule K L where
  carrier := {x | x ≠ 0 → r < D.w v x}
  zero_mem' := fun h => (h rfl).elim
  add_mem' := by
    intro x y hx hy hne
    by_cases h : x = 0
    · rw [h, zero_add] at hne ⊢
      exact hy hne
    by_cases k : y = 0
    · rw [k, add_zero] at hne ⊢
      exact hx hne
    exact (lt_min (hx h) (hy k)).trans_le (D.w_add _ _ _ h k hne)
  smul_mem' := by
    intro c x hx hn
    have hc : c ≠ 0 := fun h => hn (by rw [h,zero_smul])
    have h : x ≠ 0 := fun h => hn (by rw [h,smul_zero])
    rw [D.w_smul _ hc]
    exact hx h

theorem filtered_exchange (w : V) (P : Submodule K L) {Y Z : L} (hY : Y ∈ D.O)
    (hZ : Z ∈ D.O) (hn : Y ∉ P) {I : Type} [Fintype I]
    (u : I → L) (hu : ∀ i, u i ∈ D.O) (hp : ∀ i, u i ∈ P)
    (he : Z - Y ∈ span K (range u)) :
    D.w w Z - D.w w Y ≤ D.e Y⁻¹ + ∑ i, D.e (u i)⁻¹ := by
  classical
  obtain ⟨A,a,ha,sp,li⟩ := exists_linearIndependent' K u
  let _ : Fintype A := Fintype.ofInjective a ha
  rw [← sp] at he
  obtain ⟨iY,iZ,hsp⟩ := Crossings.error_exchange P Y Z (u ∘ a) li (fun i => hp _) hn he
  refine (D.exchange_weight w (s := u ∘ a) hY hZ (fun i => hu _) iY iZ hsp).trans
    (add_le_add_right ?_ _)
  exact Finset.sum_le_sum_of_injOn a ha.injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => D.e_nonneg _)

/-- The short error inequality of §4.3. The proof also permits coincident
places and permits zero Z with the convention for values at zero. -/
theorem shorterr (v w : V) (_hvw : v ≠ w) {Y Z f : L} {J : Type} (s : Finset J) (G : J → L)
    (hy : Y ≠ 0) (_hz : Z ≠ 0) (hyO : Y ∈ D.O) (hzO : Z ∈ D.O)
    (hfB : f ∈ D.B) (hfO : f ∈ D.O) (hG : ∀ i ∈ s, G i ∈ D.O)
    (hf : f ≠ 0 → D.w v Y < D.w v f)
    (hgt : ∀ i ∈ s, G i ≠ 0 → D.w v Y < D.w v (G i))
    (eq : Z = Y + f + ∑ i ∈ s, G i) :
    D.w w Z - D.w w Y ≤ D.e Y⁻¹ + ∑ i ∈ s, D.e (G i)⁻¹ := by
  classical
  let P := D.above v (D.w v Y)
  let A := (D.coeffs f).support
  let u : s ⊕ A → L := Sum.elim (fun j => G j) (fun a => D.term a)
  have hc (a : A) : D.coeffs f a ≠ 0 := Finsupp.mem_support_iff.mp a.property
  have hcost (a : A) : D.term a ∈ D.O ∧ D.e (D.term a)⁻¹ = 0 :=
    D.product_cost (D.term_product (hc a))
  have hu (i) : u i ∈ D.O := by
    cases i with
    | inl j => exact hG j j.property
    | inr a => exact (hcost a).1
  have hp (i) : u i ∈ P := by
    cases i with
    | inl j => exact hgt j j.property
    | inr a =>
      have hn : f ≠ 0 := by
        intro h
        exact hc a (by simp [h])
      intro _
      change D.w v Y < D.w v (D.term a)
      rw [D.w_term (hc a)]
      exact (hf hn).trans_le (D.w_coeffs_le (hc a) _)
  have he : Z - Y ∈ span K (range u) := by
    rw [eq,add_assoc Y,add_sub_cancel_left,add_comm f]
    apply Submodule.add_mem
    · exact Submodule.sum_mem _ fun j hj => subset_span ⟨Sum.inl ⟨j,hj⟩,rfl⟩
    rw [← D.sum_coeffs hfB hfO,Finsupp.sum]
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (subset_span ⟨Sum.inr ⟨a,ha⟩,rfl⟩)
  have h := D.filtered_exchange w P hyO hzO (fun h => lt_irrefl _ (h hy)) u hu hp he
  have hn (a : A) : D.e (u (Sum.inr a))⁻¹ = 0 := (hcost a).2
  rw [Fintype.sum_sum_type] at h
  simp only [hn,Finset.sum_const_zero,add_zero] at h
  rwa [Finset.sum_subtype s (fun j => Iff.rfl)]

end Data
end Crossings.Gap

