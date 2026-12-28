module

public import Histories.Derivatives

/-! Only finitely many shorter-history points can undercut the exact-length minimum. The stronger closed interval includes the minimum itself. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i : ℤ} {c : ℝ}

lemma derived_above_min (hx : x%2 = 1) (h : c ∈ derivedSet (points x i)) :
    exactMin x i < c := by
  have hm := (minima hx i).1.2 (derivedSet_subset_closure _ h)
  refine lt_of_le_of_ne hm ?_
  rintro rfl
  obtain ⟨d,⟨hd,hd'⟩,hne⟩ := accPt_iff_nhds.mp h _
    (future_local hx i (future_below hx (points_subset _ _ (exact_least hx i).1)))
  exact hne (le_antisymm (hd (points_subset _ _ hd')).1 ((exact_least hx i).2 hd'))

theorem finite_initial (hx : x%2=1) (i : ℤ) :
    (closure (future x i) ∩ Set.Iic (exactMin x i)).Finite := by
  let S := closure (future x i) ∩ Set.Iic (exactMin x i)
  have hs : S ⊆ Set.Icc (floorAt x i) (exactMin x i) :=
    fun _ h => ⟨(minima hx i).2.2 h.1,h.2⟩
  by_contra h
  obtain ⟨c,hc,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact
    (show S.Infinite from h) isCompact_Icc hs
  have he : derivedSet (closure (future x i)) = derivedSet (closure (points x i)) := by
    obtain ⟨ha,hb⟩ := derivatives hx i (show 0 < 1 by decide)
    exact hb.trans ha.symm
  have hd : c ∈ derivedSet (closure (future x i)) :=
    derivedSet_mono S _ Set.inter_subset_left ha
  rw [he,derivedSet_closure] at hd
  exact (derived_above_min hx hd).not_ge hc.2

end
end Collatz.Histories
