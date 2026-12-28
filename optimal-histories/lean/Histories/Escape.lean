module

public import Histories.Component

/-! Recovery for nonrepeating orbits. The result is a least-upper-bound statement over all odd starts in the component. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def orbitEnergies (x : ℕ) := {u : ℝ | ∃ z, z%2 = 1 ∧ Meets x z ∧ infinityCost z = u}

def escapeEnergy (x : ℕ) := sSup (orbitEnergies x)

lemma Escapes.single (he : Escapes x) {i l : ℤ} (h : Source x i z) (h' : Source x l z) :
    i = l := by
  obtain ⟨_,_,n,k,hi,h₁,_⟩ := h
  obtain ⟨_,_,a,b,hl,h₂,_⟩ := h'
  have := he.phase h₁ h₂
  omega

lemma floor_below_roof (hx : x%2 = 1) (he : Escapes x) (i : ℤ) :
    floorAt x i < infinityCost x :=
  (below_iff hx he _).mp (future_below hx (floor_least hx i).1)

lemma floor_bounded_interval (hx : x%2 = 1) (he : Escapes x)
    {B : ℝ} (hB : B ∈ upperBounds (orbitEnergies x)) (i l : ℤ) :
    floorAt x l - floorAt x i ≤ B := by
  obtain ⟨_,_,z,hz⟩ := (floor_least hx i).1
  have h := hB (show infinityCost z ∈ orbitEnergies x from ⟨z,hz.1,hz.meets,rfl⟩)
  linarith only [h,hz.escape_eq hx he,floor_below_roof hx he l]

lemma escape_partial (hx : x%2 = 1) (he : Escapes x) (n : ℕ) :
    cost n x < component x := by
  obtain ⟨N,hN⟩ := above_phase hx (c := cost n x)
    ((below_iff hx he _).mpr (cost_lt_infinity hx he n))
  have h₁ : cost n x < floorAt x (0+(↑(N+1:ℕ):ℤ)) :=
    hN (by omega) _ (floor_least hx _).1
  have h₂ : floorAt x 0 ≤ 0 := (floor_least hx 0).2
    (points_subset x _ ⟨x,self_point hx⟩)
  apply lt_of_lt_of_le _ (interval_lower (i := 0) (m := N+1) hx ?_)
  · linarith only [h₁,h₂]
  intro a b z _ _ ha hb
  have := he.single ha hb
  omega

theorem orbit_le_component (hx : x%2 = 1) (he : Escapes x) :
    infinityCost x ≤ component x :=
  le_of_tendsto (infinity_limit hx he)
    (Eventually.of_forall (fun n => (escape_partial hx he n).le))

theorem escaping_lub (hx : x%2 = 1) (he : Escapes x) :
    IsLUB (orbitEnergies x) (component x) := by
  constructor
  · rintro _ ⟨z,hz,hm,rfl⟩
    rw [hm.component_eq]
    exact orbit_le_component hz (he.transfer hm)
  intro B hB
  apply (part_sum x).tsum_le_of_sum_le
  intro S
  obtain ⟨P,hP⟩ := finite_phases x S
  exact (finite_coverage hx hP).trans (floor_bounded_interval hx he hB _ _)

theorem escape_recovery (hx : x%2 = 1) (he : Escapes x) :
    component x = escapeEnergy x :=
  ((escaping_lub hx he).csSup_eq ⟨_,x,hx,Meets.refl _,rfl⟩).symm

theorem escape_positive (hx : x%2 = 1) (he : Escapes x) : 0 < component x :=
  (cost_nn 0 x).trans_lt (escape_partial hx he 0)

end
end Collatz.Histories
