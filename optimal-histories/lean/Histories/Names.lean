module

public import Histories.Cycle
public import Histories.Escape

/-! An intrinsic component name. Every component has a permanent winner, including every escaping component. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

theorem component_pos (hx : x%2 = 1) : 0 < component x := by
  by_cases he : Escapes x
  · exact escape_positive hx he
  exact component_positive_cycle hx (not_escape_iff.mp he)

theorem has_permanent (hx : x%2 = 1) : ∃ z, Meets x z ∧ Permanent z := by
  by_contra! h
  have hz : inPart x = fun _ => 0 := by
    funext z
    exact le_antisymm (le_of_not_gt fun hp => h z (part_pos.mp hp).1 (part_pos.mp hp).2)
      (part_nn _ _)
  have h' := component_pos hx
  simp [component,hz] at h'

def name (x : ℕ) := if h : x%2 = 1 then Nat.find (has_permanent h) else 0
def tag (x : ℕ) := (name x, period x)

lemma name_spec (hx : x%2 = 1) : Meets x (name x) ∧ Permanent (name x) := by
  rw [name,dite_eq_left hx]
  exact Nat.find_spec (has_permanent hx)

lemma name_le (hx : x%2 = 1) (hm : Meets x z) (hz : Permanent z) : name x ≤ z := by
  rw [name,dite_eq_left hx]
  exact Nat.find_min' (has_permanent hx) ⟨hm,hz⟩

theorem name_eq (hx : x%2 = 1) (hz : z%2 = 1) : name x = name z ↔ Meets x z := by
  obtain ⟨h₁,p₁⟩ := name_spec hx
  obtain ⟨h₂,p₂⟩ := name_spec hz
  constructor
  · intro h
    rw [h] at h₁
    exact h₁.trans h₂.symm
  intro hm
  exact le_antisymm (name_le hx (hm.trans h₂) p₂) (name_le hz (hm.symm.trans h₁) p₁)

theorem tag_eq (hx : x%2 = 1) (hz : z%2 = 1) : tag x = tag z ↔ Meets x z := by
  rw [tag,tag,Prod.mk.injEq,name_eq hx hz]
  exact ⟨And.left,fun h => ⟨h,h.period_eq⟩⟩

lemma tag_name (hx : x%2 = 1) : tag (name x) = tag x :=
  (tag_eq (name_spec hx).2.odd hx).mpr (name_spec hx).1.symm

lemma name_one : name 1 = 1 := by
  have h := name_le (by decide : 1%2=1) (Meets.refl _) permanent_one
  have h' := (name_spec (by decide : 1%2=1)).2.odd
  omega

lemma period_one : period 1 = 1 := by
  have h : Returns 1 0 1 := ⟨one_pos,U_one⟩
  have h₁ := h.minimal.2
  have h₂ := h.minimal.1.1
  omega

lemma component_one : component 1 = log (4/3) := by
  have h : 1 ∈ periodicPts U := mk_mem_periodicPts one_pos (show IsPeriodicPt U 1 1 from U_one)
  rw [cycle_sum (by decide) h,minimalPeriod_eq_one_iff_isFixedPt.mpr U_one,
    cost_one,Nat.cast_one,one_mul,toll_one]

end
end Collatz.Histories
