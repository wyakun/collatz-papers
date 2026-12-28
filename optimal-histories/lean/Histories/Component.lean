module

public import Histories.Stability

/-! Finite phase intervals account exactly for their permanent atoms. Summation uses finite sets first, so no ordering of an infinite family is implicit. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i : ℤ} {S : Finset ℕ}

def inPart (x z : ℕ) := if Meets x z then atom z else 0
def component (x : ℕ) := ∑' z, inPart x z

lemma part_nn (x z : ℕ) : 0 ≤ inPart x z := by
  unfold inPart
  split
  · exact atom_nn _
  exact le_rfl

lemma part_le (x z : ℕ) : inPart x z ≤ atom z := by
  unfold inPart
  split
  · exact le_rfl
  exact atom_nn _

lemma part_pos : 0 < inPart x z ↔ Meets x z ∧ Permanent z := by
  by_cases h : Meets x z
  · simp [inPart,h,atom_positive]
  simp [inPart,h]

lemma part_sum (x : ℕ) : Summable (inPart x) :=
  Summable.of_nonneg_of_le (part_nn _) (part_le _) atom_summable

lemma component_nn (x : ℕ) : 0 ≤ component x := tsum_nonneg (part_nn x)

lemma Meets.component_eq (h : Meets x z) : component x = component z := by
  apply tsum_congr
  intro y
  have he : Meets x y ↔ Meets z y := ⟨h.symm.trans,h.trans⟩
  simp only [inPart,he]

theorem interval_sum (x : ℕ) (i : ℤ) (m : ℕ) :
    ∑ k ∈ range m, share x (i+k) = floorAt x (i+m) - floorAt x i := by
  simpa [share,add_assoc] using sum_range_sub (fun k : ℕ => floorAt x (i+k)) m

lemma positive_filter {f : ℕ → ℝ} (h : ∀ z, 0 ≤ f z) (S : Finset ℕ) :
    ∑ z ∈ S.filter (fun z => 0 < f z), f z = ∑ z ∈ S, f z :=
  sum_filter_of_ne (fun z _ he => lt_of_le_of_ne (h z) he.symm)

lemma finite_coverage (hx : x%2 = 1)
    (h : ∀ z ∈ S, Meets x z → Permanent z → ∃ k < m, Source x (i+k) z) :
    ∑ z ∈ S, inPart x z ≤ floorAt x (i+m) - floorAt x i := by
  let A := S.filter fun z => 0 < inPart x z
  have ha (z : ℕ) : ∃ k, z ∈ A → k < m ∧ Source x (i+k) z := by
    by_cases hz : z ∈ A
    · obtain ⟨hs,hp⟩ := mem_filter.mp hz
      obtain ⟨hm,hz⟩ := part_pos.mp hp
      obtain ⟨k,hk⟩ := h z hs hm hz
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h' => (hz h').elim⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp ha
  have hp (z : ℕ) (hz : z ∈ A) : Permanent z := (part_pos.mp (mem_filter.mp hz).2).2
  rw [← positive_filter (part_nn x) S,← interval_sum]
  apply sum_le_sum_of_injOn g
  · intro z hz u hu e
    have h₁ := (hg z hz).2
    rw [e] at h₁
    exact winner_unique hx (hp z hz) h₁ (hp u hu) (hg u hu).2
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hg z hz).1
  · intro z hz
    exact (part_le x z).trans_eq (phase_mass hx (hp z hz) (hg z hz).2)
  · exact fun _ _ _ => share_nn hx _

lemma interval_lower (hx : x%2 = 1)
    (hi : ∀ ⦃a b z : ℕ⦄, a < m → b < m → Source x (i+a) z → Source x (i+b) z → a = b) :
    floorAt x (i+m) - floorAt x i ≤ component x := by
  let f := fun k : ℕ => share x (i+k)
  let A := (range m).filter fun k => 0 < f k
  have ha (k : ℕ) : ∃ z, k ∈ A → Permanent z ∧ Source x (i+k) z := by
    by_cases h : k ∈ A
    · obtain ⟨z,hz⟩ := share_winner hx (i := i+k) (mem_filter.mp h).2
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun e => (h e).elim⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp ha
  rw [← interval_sum,← positive_filter (f := f) (fun _ => share_nn hx _) (range m)]
  apply le_trans _ ((part_sum x).sum_le_tsum (A.image g) (fun _ _ => part_nn _ _))
  apply sum_le_sum_of_injOn g
  · intro a ha b hb e
    have he := (hg a ha).2
    rw [e] at he
    exact hi (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
      he (hg b hb).2
  · exact Subset.refl _
  · intro k hk
    obtain ⟨hz,hp⟩ := hg k hk
    rw [inPart,ite_eq_left hp.meets,phase_mass hx hz hp]
  exact fun _ _ _ => part_nn _ _

lemma finite_phases (x : ℕ) (S : Finset ℕ) :
    ∃ P : ℕ, ∀ z ∈ S, Meets x z → Permanent z →
      ∃ k < 2*P+1, Source x (-(P:ℤ)+k) z := by
  apply Eventually.exists (f := atTop)
  apply (eventually_all_finset _).mpr
  intro z _
  by_cases h : Meets x z ∧ Permanent z
  · obtain ⟨i,hi⟩ := h.1.source h.2.odd
    filter_upwards [eventually_ge_atTop i.natAbs] with P hp _ _
    exact ⟨(i+P).toNat,by omega,by rwa [show -(P:ℤ)+((i+P).toNat:ℤ)=i by omega]⟩
  exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim

end
end Collatz.Histories
