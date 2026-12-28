module
public import Crossings.Geometry.Basic

/-! Ordered packings, their covering sets, and telescoping of monotone increments. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology


variable {a b c d : ℝ} {L M : Family} {C D : ℝ → ℝ → Prop}

@[simp] theorem weight_nil (w : ℝ → ℝ → ℝ) : weight w [] = 0 := rfl

@[simp] theorem weight_cons (w : ℝ → ℝ → ℝ) (l r : ℝ) (L : Family) :
    weight w ((l,r)::L) = w l r + weight w L := by simp [weight]

@[simp] theorem weight_append (w : ℝ → ℝ → ℝ) (L M : Family) :
    weight w (L ++ M) = weight w L + weight w M := by simp [weight]

@[simp] theorem len_nil : len [] = 0 := rfl

@[simp] theorem len_cons (l r : ℝ) (L : Family) :
    len ((l,r)::L) = r-l + len L := weight_cons _ _ _ _

@[simp] theorem len_append (L M : Family) : len (L ++ M) = len L + len M := weight_append _ _ _

def closedCovered (L : Family) : Set ℝ := ⋃ i ∈ L, Icc i.1 i.2

@[simp] theorem covered_nil : covered [] = ∅ := by simp [covered]

@[simp] theorem closedCovered_nil : closedCovered [] = ∅ := by simp [closedCovered]

@[simp] theorem covered_cons (l r : ℝ) (L : Family) :
    covered ((l,r)::L) = Ioo l r ∪ covered L := by simp [covered]

@[simp] theorem closedCovered_cons (l r : ℝ) (L : Family) :
    closedCovered ((l,r)::L) = Icc l r ∪ closedCovered L := by simp [closedCovered]

@[simp] theorem closedCovered_append (L M : Family) :
    closedCovered (L ++ M) = closedCovered L ∪ closedCovered M := by
  induction L with
  | nil => simp
  | cons p _ ih => obtain ⟨l,r⟩ := p; simp [ih,union_assoc]

theorem isOpen_covered (L : Family) : IsOpen (covered L) :=
  isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo))

theorem isCompact_closedCovered (L : Family) : IsCompact (closedCovered L) :=
  L.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)

theorem closedCovered_countable (L : Family) : (closedCovered L \ covered L).Countable := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [closedCovered_cons,covered_cons]
    apply ((countable_singleton l).union ((countable_singleton r).union ih)).mono
    rintro x ⟨hx,hn⟩
    rcases hx with ⟨hl,hr⟩|h
    · rcases hl.eq_or_lt with e|el
      · exact Or.inl e.symm
      rcases hr.eq_or_lt with e|er
      · exact Or.inr (Or.inl e)
      · exact False.elim (hn (Or.inl ⟨el,er⟩))
    · exact Or.inr (Or.inr ⟨h,fun m => hn (Or.inr m)⟩)

theorem covered_sub (L : Family) : covered L ⊆ closedCovered L :=
  iUnion_mono (fun _ => iUnion_mono (fun _ => Ioo_subset_Icc_self))

namespace Packed

theorem le (P : Packed C a b L) : a ≤ b := by
  induction L generalizing a with
  | nil => exact P
  | cons q _ ih =>
    obtain ⟨l,r⟩ := q
    rw [Packed] at P
    exact P.1.trans (P.2.1.trans (ih P.2.2.2))

theorem left (P : Packed C a b L) (h : c ≤ a) : Packed C c b L := by
  cases L with
  | nil => exact h.trans P
  | cons q _ =>
    obtain ⟨l,r⟩ := q
    rw [Packed] at P ⊢
    exact ⟨h.trans P.1,P.2⟩

theorem right (P : Packed C a b L) (h : b ≤ c) : Packed C a c L := by
  induction L generalizing a with
  | nil => exact P.le.trans h
  | cons q _ ih =>
    obtain ⟨l,r⟩ := q
    rw [Packed] at P ⊢
    exact ⟨P.1,P.2.1,P.2.2.1,ih P.2.2.2⟩

theorem mem (P : Packed C a b L) {q : Segment} (h : q ∈ L) :
    a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b ∧ C q.1 q.2 := by
  induction L generalizing a with
  | nil => simp at h
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    rcases List.mem_cons.mp h with rfl|h'
    · exact ⟨P.1,P.2.1,P.2.2.2.le,P.2.2.1⟩
    obtain ⟨le,rest⟩ := ih P.2.2.2 h'
    exact ⟨P.1.trans (P.2.1.trans le),rest⟩

theorem mono (P : Packed C a b L) (h : ∀ l r, a ≤ l → l ≤ r → r ≤ b → C l r → D l r) :
    Packed D a b L := by
  induction L generalizing a with
  | nil => exact P.le
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P ⊢
    refine ⟨P.1,P.2.1,h _ _ P.1 P.2.1 P.2.2.2.le P.2.2.1,ih P.2.2.2 ?_⟩
    exact fun x y h₁ => h x y (P.1.trans (P.2.1.trans h₁))

theorem append (P : Packed C a b L) (Q : Packed C b c M) : Packed C a c (L++M) := by
  induction L generalizing a with
  | nil => exact Q.left P.le
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    rw [List.cons_append,Packed]
    exact ⟨P.1,P.2.1,P.2.2.1,ih P.2.2.2⟩

theorem closedCovered_subset (P : Packed C a b L) : closedCovered L ⊆ Icc a b := by
  refine iUnion_subset (fun i => iUnion_subset (fun hi => ?_))
  exact Icc_subset_Icc (P.mem hi).1 (P.mem hi).2.2.1

theorem covered_subset (P : Packed C a b L) : covered L ⊆ Ioo a b := by
  refine iUnion_subset (fun i => iUnion_subset (fun hi => ?_))
  exact Ioo_subset_Ioo (P.mem hi).1 (P.mem hi).2.2.1

theorem weight_nonneg (P : Packed C a b L) {w : ℝ → ℝ → ℝ}
    (hw : ∀ l r, l ≤ r → 0 ≤ w l r) : 0 ≤ weight w L := by
  induction L generalizing a with
  | nil => simp
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    rw [weight_cons]
    exact add_nonneg (hw _ _ P.2.1) (ih P.2.2.2)

theorem weight_le (P : Packed C a b L) {w : ℝ → ℝ → ℝ}
    (hw : ∀ l r, l ≤ r → 0 ≤ w l r) (add : ∀ l m r, w l r = w l m + w m r) :
    weight w L ≤ w a b := by
  induction L generalizing a with
  | nil => exact hw _ _ P.le
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    rw [weight_cons,add a l b,add l r b]
    exact (add_le_add le_rfl (ih P.2.2.2)).trans (le_add_of_nonneg_left (hw _ _ P.1))

theorem len_nonneg (P : Packed C a b L) : 0 ≤ len L :=
  P.weight_nonneg (fun _ _ h => sub_nonneg.mpr h)

theorem len_le (P : Packed C a b L) : len L ≤ b-a :=
  P.weight_le (fun _ _ h => sub_nonneg.mpr h) (fun _ _ _ => by ring)

end Packed

theorem packed_closed_null (L : Family) :
    volume (closedCovered L \ covered L) = 0 :=
  (closedCovered_countable L).measure_zero _

theorem Packed.covered_eq_len (P : Packed C a b L) : volume.real (covered L) = len L := by
  induction L generalizing a with
  | nil => simp
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    have dis : Disjoint (Ioo l r) (covered L) :=
      Set.disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2.le (P.2.2.2.covered_subset hy).1)
    have fin : volume (covered L) ≠ ⊤ :=
      measure_ne_top_of_subset (covered_sub L) (isCompact_closedCovered L).measure_lt_top.ne
    rw [covered_cons,measureReal_union' dis measurableSet_Ioo (by simp [Real.volume_Ioo]) fin,
      Real.volume_real_Ioo_of_le P.2.1,ih P.2.2.2,len_cons]

theorem Packed.closedCovered_eq_len (P : Packed C a b L) :
    volume.real (closedCovered L) = len L := by
  have n : volume.real (closedCovered L \ covered L) = 0 := by
    rw [Measure.real,packed_closed_null,ENNReal.toReal_zero]
  rw [measureReal_sdiff (covered_sub L) (isOpen_covered L).measurableSet
    (isCompact_closedCovered L).measure_lt_top.ne,P.covered_eq_len] at n
  exact sub_eq_zero.mp n

def mapped (f : ℝ → ℝ) (L : Family) : Family := L.map (fun i => (f i.1, f i.2))

@[simp] theorem mapped_nil (f : ℝ → ℝ) : mapped f [] = [] := rfl

@[simp] theorem mapped_cons (f : ℝ → ℝ) (l r : ℝ) (L : Family) :
    mapped f ((l,r)::L) = (f l,f r) :: mapped f L := rfl

theorem Packed.map (P : Packed C a b L) {f : ℝ → ℝ} (hf : Monotone f)
    (h : ∀ l r, l ≤ r → C l r → D (f l) (f r)) : Packed D (f a) (f b) (mapped f L) := by
  induction L generalizing a with
  | nil => exact hf P.le
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    rw [mapped_cons,Packed]
    exact ⟨hf P.1,hf P.2.1,h _ _ P.2.1 P.2.2.1,ih P.2.2.2⟩

theorem closedCovered_image {f : ℝ → ℝ} (hf : Monotone f) (L : Family) :
    f '' closedCovered L ⊆ closedCovered (mapped f L) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [mapped_cons,closedCovered_cons,closedCovered_cons,image_union]
    exact union_subset_union (hf.image_Icc_subset) ih

theorem len_mapped (f : ℝ → ℝ) (L : Family) :
    len (mapped f L) = weight (fun l r => f r - f l) L := by
  simp [len, mapped, weight, Function.comp_def]

end Crossings.Geometry
