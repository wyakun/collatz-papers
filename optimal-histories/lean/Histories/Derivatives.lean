module

public import Histories.Order

/-! Exact derivatives of the two closed phase sets, including the intersection at the first infinite ordinal. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i l : ℤ} {c : ℝ}

lemma derived_near {S : Set ℝ} :
    c ∈ derivedSet S ↔ ∀ ε > 0, ∃ d ∈ S, d ≠ c ∧ |c-d| < ε := by
  rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt,
    Metric.mem_closure_iff]
  simp only [Set.mem_sdiff,Set.mem_singleton_iff,Real.dist_eq,and_assoc,ne_eq]

lemma unit_approach (x : ℕ) (i : ℤ) : units x (i+1) ⊆ derivedSet (units x i) := by
  rintro c ⟨z,h,hz⟩
  apply derived_near.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := toll_small hε
  obtain ⟨y,hy,hu,he⟩ := large_pred ⟨h.1,hz⟩ M
  have hp := toll_pos hu.1
  refine ⟨c-toll y,⟨y,point_units_back h hu.1 he,hu.2⟩,by linarith,?_⟩
  rw [sub_sub_cancel,abs_of_pos hp]
  exact hM y hy

lemma all_unit_approach (x : ℕ) (i : ℤ) : futureUnits x (i+1) ⊆ derivedSet (units x i) := by
  have h (d : ℕ) : units x (i+1+d) ⊆ derivedSet (units x i) := by
    induction d with
    | zero => simpa using unit_approach x i
    | succ d ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (unit_approach x _).trans ((derivedSet_subset_closure _).trans
        (closure_minimal ih (isClosed_derivedSet _)))
  rintro b ⟨l,hl,hb⟩
  exact h (l-(i+1)).toNat (by rw [show i+1+((l-(i+1)).toNat:ℤ)=l by omega]; exact hb)

lemma roof_approach (hx : x%2 = 1) (i : ℤ) : roof x ⊆ derivedSet (units x i) := by
  rintro _ ⟨he,rfl⟩
  apply closure_minimal (all_unit_approach x i) (isClosed_derivedSet _)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := above_phase hx
    ((below_iff hx he (infinityCost x-ε)).mpr (by linarith))
  let l := max (N:ℤ) i + 1
  obtain ⟨d,hd⟩ := unit_points x l
  have h : d ∈ future x l := points_subset _ _ (units_subset _ _ hd)
  have h₁ := (below_iff hx he _).mp (future_below hx h)
  have h₂ := hN (show (N:ℤ) < l by unfold l; omega) d h
  exact ⟨d,⟨l,by unfold l; omega,hd⟩,by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h₁)]; linarith⟩

lemma derived_upper (hx : x%2 = 1) (i : ℤ) :
    derivedSet (future x i) ⊆ futureUnits x (i+1) ∪ roof x := by
  intro c hc
  rcases future_closure hx i (derivedSet_subset_closure _ hc) with h|h
  · obtain ⟨d,⟨hd,hd'⟩,hne⟩ := accPt_iff_nhds.mp hc _ (future_local hx i (future_below hx h))
    exact Or.inl ((hd hd').2 (lt_of_le_of_ne (hd hd').1 hne))
  exact Or.inr h

theorem derived_sandwich (hx : x%2 = 1) {S : Set ℝ} (h₁ : units x i ⊆ S)
    (h₂ : S ⊆ future x i) :
    derivedSet S = futureUnits x (i+1) ∪ roof x := by
  apply Set.Subset.antisymm
  · exact (derivedSet_mono _ _ h₂).trans (derived_upper hx _)
  exact (Set.union_subset (all_unit_approach x i) (roof_approach hx i)).trans
    (derivedSet_mono _ _ h₁)

lemma closure_units (hx : x%2 = 1) (i : ℤ) :
    closure (units x i) = futureUnits x i ∪ roof x := by
  rw [closure_eq_self_union_derivedSet,derived_sandwich hx (Set.Subset.refl _)
    ((units_subset _ _).trans (points_subset _ _)),← Set.union_assoc]
  congr 1
  ext c
  constructor
  · rintro (h | ⟨l,hl,h⟩)
    · exact ⟨i,le_rfl,h⟩
    exact ⟨l,by omega,h⟩
  rintro ⟨l,hl,h⟩
  rcases hl.eq_or_lt with e|e
  · exact Or.inl (e.symm ▸ h)
  exact Or.inr ⟨l,by omega,h⟩

lemma iterated_aux (hx : x%2 = 1) {S : Set ℝ} (h₁ : units x i ⊆ S)
    (h₂ : S ⊆ future x i) (d : ℕ) :
    derivedSet^[d+1] (closure S) = closure (units x (i+(d+1:ℕ))) := by
  induction d with
  | zero =>
    rw [iterate_one,derivedSet_closure,derived_sandwich hx h₁ h₂,closure_units hx]
    simp
  | succ d ih =>
    rw [iterate_succ_apply',ih,derivedSet_closure,derived_sandwich hx (Set.Subset.refl _)
      ((units_subset _ _).trans (points_subset _ _)),closure_units hx]
    simp [add_assoc]

theorem derivatives (hx : x%2 = 1) (i : ℤ) (hd : 0 < n) :
    derivedSet^[n] (closure (points x i)) = futureUnits x (i+n) ∪ roof x ∧
    derivedSet^[n] (closure (future x i)) = futureUnits x (i+n) ∪ roof x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact ⟨(iterated_aux hx (units_subset x i) (points_subset x i) d).trans (closure_units hx _),
    (iterated_aux hx ((units_subset x i).trans (points_subset _ _)) (Set.Subset.refl _) d).trans
      (closure_units hx _)⟩

lemma omega_aux (hx : x%2 = 1) {S : Set ℝ} (h₁ : units x i ⊆ S)
    (h₂ : S ⊆ future x i) : (⋂ n : ℕ, derivedSet^[n] (closure S)) = roof x := by
  ext c
  rw [Set.mem_iInter]
  constructor
  · intro h
    by_contra hn
    have h₀ : c ∈ closure (future x i) := closure_mono h₂ (h 0)
    have hb := future_below hx ((future_closure hx i h₀).resolve_right hn)
    obtain ⟨N,hN⟩ := above_phase hx hb
    let d := N+(-i).toNat
    have hc := h (d+1)
    rw [iterated_aux hx h₁ h₂,closure_units hx] at hc
    obtain ⟨l,hl,hc⟩ := hc.resolve_right hn
    exact (lt_irrefl c) (hN (show (N:ℤ) < l by unfold d at hl; omega) _
      (points_subset _ _ (units_subset _ _ hc)))
  intro h n
  cases n with
  | zero =>
    exact closure_mono h₁ (derivedSet_subset_closure _ (roof_approach hx i h))
  | succ d =>
    rw [iterated_aux hx h₁ h₂,closure_units hx]
    exact Or.inr h

theorem omega_derivatives (hx : x%2 = 1) (i : ℤ) :
    (⋂ n : ℕ, derivedSet^[n] (closure (points x i))) = roof x ∧
    (⋂ n : ℕ, derivedSet^[n] (closure (future x i))) = roof x :=
  ⟨omega_aux hx (units_subset _ _) (points_subset _ _),
   omega_aux hx ((units_subset _ _).trans (points_subset _ _)) (Set.Subset.refl _)⟩

end
end Collatz.Histories
