module
public import Crossings.Geometry.Packing
public import Crossings.Geometry.Gain

/-! The supremum is unchanged by ordering the segments or removing degenerate ones. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {w : ℝ → ℝ → ℝ} {C : ℝ → ℝ → Prop} {a b : ℝ} {L : Family}

def DisjointInteriors (F : Finset Segment) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Ioo i.1 i.2) (Ioo j.1 j.2)

theorem sort_family (zero : ∀ t, w t t = 0) (F : Finset Segment)
    (hab : a ≤ b) (adm : ∀ i ∈ F, a ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ b ∧ C i.1 i.2)
    (dis : DisjointInteriors F) :
    ∃ L, Packed C a b L ∧ weight w L = ∑ i ∈ F, w i.1 i.2 := by
  classical
  induction F using Finset.strongInductionOn generalizing a with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],hab,by simp⟩
    have less (i) : DisjointInteriors (F.erase i) := by
      intro j hj k hk e
      exact dis j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) e
    by_cases point : ∃ i ∈ F, i.1 = i.2
    · obtain ⟨i,hi,e⟩ := point
      obtain ⟨M,P,h⟩ := ih _ (Finset.erase_ssubset hi) hab
        (fun _ hj => adm _ (Finset.mem_of_mem_erase hj)) (less i)
      refine ⟨M,P,?_⟩
      rw [← Finset.add_sum_erase _ _ hi, h,e,zero,zero_add]
    obtain ⟨i,hi,first⟩ := Finset.exists_min_image F Prod.fst ne
    have head := adm i hi
    have after : ∀ j ∈ F.erase i, i.2 ≤ j.1 := by
      intro j hj
      obtain ⟨e,m⟩ := Finset.mem_erase.mp hj
      have l := first j m
      have pos : j.1 < j.2 := lt_of_le_of_ne (adm j m).2.1 (fun t => point ⟨j,m,t⟩)
      by_contra! ov
      obtain ⟨x,jx,xmin⟩ := exists_between (lt_min ov pos)
      exact disjoint_left.mp (dis i hi j m e.symm)
        ⟨l.trans_lt jx,xmin.trans_le (min_le_left _ _)⟩ ⟨jx,xmin.trans_le (min_le_right _ _)⟩
    obtain ⟨M,P,h⟩ := ih _ (Finset.erase_ssubset hi) head.2.2.1
      (fun j hj => ⟨after j hj,(adm _ (Finset.mem_of_mem_erase hj)).2⟩) (less i)
    refine ⟨(i.1,i.2)::M,⟨head.1,head.2.1,head.2.2.2,P⟩,?_⟩
    rw [weight_cons,h,← Finset.add_sum_erase _ _ hi]

theorem Packed.as_finset (P : Packed C a b L) (zero : ∀ t, w t t = 0) :
    ∃ F : Finset Segment,
      (∀ i ∈ F, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b ∧ C i.1 i.2) ∧
      DisjointInteriors F ∧ weight w L = ∑ i ∈ F, w i.1 i.2 := by
  classical
  induction L generalizing a with
  | nil => exact ⟨∅,by simp,by simp [DisjointInteriors],by simp⟩
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    obtain ⟨F,adm,dis,wF⟩ := ih P.2.2.2
    have old : ∀ i ∈ F, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b ∧ C i.1 i.2 :=
      fun i hi => ⟨P.1.trans (P.2.1.trans (adm i hi).1),(adm i hi).2⟩
    rcases P.2.1.eq_or_lt with rfl|lt
    · exact ⟨F,old,dis,by rw [weight_cons,zero,zero_add,wF]⟩
    have ne : (l,r) ∉ F := fun h => lt.not_ge (adm _ h).1
    have cross (i) (hi : i ∈ F) : Disjoint (Ioo l r) (Ioo i.1 i.2) :=
      disjoint_left.mpr (fun _ hx hy => not_lt.mpr (hx.2.le.trans (adm i hi).1) hy.1)
    refine ⟨insert (l,r) F,?_,?_,by rw [weight_cons,wF,Finset.sum_insert ne]⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact ⟨P.1,lt,P.2.2.2.le,P.2.2.1⟩
      · exact old _ h
    · intro i hi j hj e
      rcases Finset.mem_insert.mp hi with rfl|hi' <;>
        rcases Finset.mem_insert.mp hj with rfl|hj'
      · contradiction
      · exact cross _ hj'
      · exact (cross _ hi').symm
      · exact dis _ hi' _ hj' e

/-- Supremum over finite sets of closed intervals in V with pairwise
disjoint interiors, without any ordering or positive-length assumption. -/
def familySup (V : Set ℝ) (w : ℝ → ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : Finset Segment,
    (∀ i ∈ F, i.1 ≤ i.2 ∧ Icc i.1 i.2 ⊆ V) ∧ DisjointInteriors F ∧
    r = ∑ i ∈ F, w i.1 i.2}

theorem Window.cap_eq_familySup (W : Window U H J x) (S : ℝ → ℝ → Prop) (hab : a ≤ b) :
    W.cap S a b = familySup (W.removed S ∩ Ioo a b) W.e := by
  unfold Window.cap familySup
  congr 1
  ext r
  constructor
  · rintro ⟨L,P,rfl⟩
    obtain ⟨F,adm,dis,h⟩ := P.as_finset W.e_self
    exact ⟨F,fun i hi => ⟨(adm i hi).2.1.le,(adm i hi).2.2.2⟩,dis,h⟩
  · rintro ⟨F,adm,dis,rfl⟩
    have m (i) (hi : i ∈ F) : a ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ b ∧
        Icc i.1 i.2 ⊆ W.removed S ∩ Ioo a b := by
      obtain ⟨le,sub⟩ := adm i hi
      exact ⟨(sub (left_mem_Icc.mpr le)).2.1.le,le,(sub (right_mem_Icc.mpr le)).2.2.le,sub⟩
    obtain ⟨L,P,h⟩ := sort_family (C := fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b)
      W.e_self F hab m dis
    exact ⟨L,P,h.symm⟩

end Crossings.Geometry
