module

public import Histories.Local
public import Histories.Fixed

/-! The lower phase sets are well ordered. Both minima are realized by actual odd starts, and the same minima work in the closures. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

variable {i l : ℤ} {c : ℝ}

lemma future_nonempty (x : ℕ) (i : ℤ) : (future x i).Nonempty :=
  ((unit_points x i).mono (units_subset _ _)).mono (points_subset _ _)

lemma above_phase (hx : x%2 = 1) (hc : Below x c) :
    ∃ N : ℕ, ∀ ⦃i : ℤ⦄, (N:ℤ) < i → ∀ d ∈ future x i, c < d := by
  obtain ⟨N,hN⟩ := common_time hx hc
  refine ⟨N,?_⟩
  rintro i hi d ⟨l,hl,z,hz⟩
  by_contra! h
  obtain ⟨k,hk,_⟩ := hN hz h
  omega

lemma future_bdd (hx : x%2 = 1) (i : ℤ) : BddBelow (future x i) := by
  obtain ⟨N,h⟩ := common_time hx (c := 0) ⟨1,cost_pos hx one_pos⟩
  let M := N+(-i).toNat
  refine ⟨-(M:ℝ)*toll 1,?_⟩
  rintro d ⟨l,h₁,z,hz⟩
  by_cases hd : d ≤ 0
  · obtain ⟨k,hk,_,hc⟩ := h hz hd
    have hm : k ≤ M := by unfold M; omega
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm) (toll_nn 1)
    linarith only [cost_nn N x,cost_bound hz.1 k,h₂,hc]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by simp) (toll_nn _)) (not_le.mp hd).le

theorem future_wf (hx : x%2 = 1) (i : ℤ) : (future x i).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf h
  have hb : BddBelow (Set.range f) := (future_bdd hx i).mono (Set.range_subset_iff.mpr h)
  let c := ⨅ j, f j
  have hl (j : ℕ) : c < f j :=
    (ciInf_le hb (j+1)).trans_lt (hf (Nat.lt_succ_self _))
  obtain ⟨k,hk⟩ := future_below hx (h 0)
  have ht := tendsto_atTop_ciInf hf.antitone hb
  obtain ⟨j,hj⟩ := (ht.eventually (future_local hx i (c := c) ⟨k,(hl 0).trans hk⟩)).exists
  exact (hl j).not_ge (hj (h j)).1

lemma future_closure (hx : x%2 = 1) (i : ℤ) :
    closure (future x i) ⊆ future x i ∪ roof x := by
  intro c hc
  by_cases h : Below x c
  · rw [closure_eq_self_union_derivedSet] at hc
    rcases hc with hc|hc
    · exact Or.inl hc
    obtain ⟨d,⟨hd,hd'⟩,hne⟩ := accPt_iff_nhds.mp hc _ (future_local hx i h)
    obtain ⟨l,hl,hz⟩ := (hd hd').2 (lt_of_le_of_ne (hd hd').1 hne)
    exact Or.inl ⟨l,by omega,units_subset _ _ hz⟩
  have he : Escapes x := by
    by_contra he
    exact h ((not_escape_iff.mp he).above hx c)
  have hle : future x i ⊆ Set.Iic (infinityCost x) := fun _ hd =>
    ((below_iff hx he _).mp (future_below hx hd)).le
  exact Or.inr ⟨he,le_antisymm (closure_minimal hle isClosed_Iic hc)
    (le_of_not_gt (mt (below_iff hx he c).mpr h))⟩

theorem well_order (hx : x%2 = 1) (i : ℤ) :
    (closure (points x i)).IsWF ∧ (closure (future x i)).IsWF := by
  have hh : (roof x).IsWF := by
    apply (Set.finite_singleton (infinityCost x)).isWF.mono
    exact fun _ h => h.2
  have h := ((future_wf hx i).union hh).mono (future_closure hx i)
  exact ⟨h.mono (closure_mono (points_subset _ _)),h⟩

def exactMin (x : ℕ) (i : ℤ) := sInf (points x i)
def floorAt (x : ℕ) (i : ℤ) := sInf (future x i)
def share (x : ℕ) (i : ℤ) := floorAt x (i+1) - floorAt x i

lemma least_of_wf {S : Set ℝ} (hs : S.IsWF) (hne : S.Nonempty) :
    IsLeast S (sInf S) := by
  have h : IsLeast S (hs.min hne) := ⟨hs.min_mem _,fun _ hc => hs.min_le hne hc⟩
  rwa [h.csInf_eq]

theorem floor_least (hx : x%2 = 1) (i : ℤ) : IsLeast (future x i) (floorAt x i) :=
  least_of_wf (future_wf hx _) (future_nonempty _ _)

theorem exact_least (hx : x%2 = 1) (i : ℤ) : IsLeast (points x i) (exactMin x i) :=
  least_of_wf ((future_wf hx _).mono (points_subset x i))
    ((unit_points _ _).mono (units_subset _ _))

lemma least_closure {S : Set ℝ} (h : IsLeast S c) : IsLeast (closure S) c :=
  ⟨subset_closure h.1,fun _ ha => closure_minimal (show S ⊆ Set.Ici c from
    fun _ b => h.2 b) isClosed_Ici ha⟩

theorem minima (hx : x%2 = 1) (i : ℤ) :
    IsLeast (closure (points x i)) (exactMin x i) ∧
      IsLeast (closure (future x i)) (floorAt x i) :=
  ⟨least_closure (exact_least hx _),least_closure (floor_least hx _)⟩

lemma floor_mono (hx : x%2 = 1) : Monotone (floorAt x) :=
  fun i l h => (floor_least hx i).2 (future_mono x h (floor_least hx l).1)

lemma share_nn (hx : x%2 = 1) (i : ℤ) : 0 ≤ share x i :=
  sub_nonneg.mpr (floor_mono hx (by omega))

theorem floor_rec (hx : x%2 = 1) (i : ℤ) :
    floorAt x i = min (exactMin x i) (floorAt x (i+1)) := by
  apply le_antisymm
  · exact le_min ((floor_least hx _).2 (points_subset _ _ (exact_least hx _).1))
      (floor_mono hx (by omega))
  obtain ⟨l,hl,h⟩ := (floor_least hx i).1
  rcases hl.eq_or_lt with h₁|h₁
  · subst l; exact min_le_of_left_le ((exact_least hx _).2 h)
  exact min_le_of_right_le ((floor_least hx _).2 ⟨l,by omega,h⟩)

theorem share_pos (hx : x%2 = 1) (i : ℤ) :
    0 < share x i ↔ exactMin x i < floorAt x (i+1) := by
  rw [share,sub_pos,floor_rec hx i,min_lt_iff]
  simp

end
end Collatz.Histories
