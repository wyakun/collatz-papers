module
public import Crossings.Geometry.Packing
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Continuity

/-! From countably many measurable classes to finite ordered packings. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology


open Metric

variable {a b ε δ : ℝ} {C : ℝ → ℝ → Prop} {K E : Set ℝ}

/-- All sufficiently short chords of K are admissible. -/
def LocalChords (C : ℝ → ℝ → Prop) (K : Set ℝ) (δ : ℝ) : Prop :=
  ∀ l ∈ K, ∀ r ∈ K, l ≤ r → r-l ≤ δ → C l r

theorem LocalChords.subset (h : LocalChords C K δ) (sub : E ⊆ K) :
    LocalChords C E δ :=
  fun l hl r hr => h l (sub hl) r (sub hr)

theorem pack_cell (hab : a ≤ b) (sub : K ⊆ Icc a b) (comp : IsCompact K)
    (loc : LocalChords C K δ) (small : b-a ≤ δ) :
    ∃ L, Packed C a b L ∧ K ⊆ closedCovered L := by
  rcases K.eq_empty_or_nonempty with rfl|ne
  · exact ⟨[],hab,empty_subset _⟩
  obtain ⟨l,hl⟩ := comp.exists_isLeast ne
  obtain ⟨r,hr⟩ := comp.exists_isGreatest ne
  have al := (sub hl.1).1
  have rb := (sub hr.1).2
  have lr := hl.2 hr.1
  refine ⟨[(l,r)],⟨al,lr,loc _ hl.1 _ hr.1 lr (by linarith),rb⟩,?_⟩
  rw [closedCovered_cons]
  exact fun _ h => Or.inl ⟨hl.2 h,hr.2 h⟩

theorem pack_chords (hab : a ≤ b) (sub : K ⊆ Icc a b) (comp : IsCompact K)
    (hd : 0 < δ) (loc : LocalChords C K δ) :
    ∃ L, Packed C a b L ∧ K ⊆ closedCovered L := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have bound := ((div_lt_iff₀ hd).mp hn).le
  clear hn
  induction n generalizing a K with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at bound
    exact pack_cell hab sub comp loc (bound.trans hd.le)
  | succ n ih =>
    let m := min (a+δ) b
    have am : a ≤ m := le_min (by linarith) hab
    have mb : m ≤ b := min_le_right _ _
    have ma : m-a ≤ δ := sub_le_iff_le_add'.mpr (min_le_left _ _)
    have bm : b-m ≤ n*δ := by
      push_cast at bound
      rw [sub_le_iff_le_add',← sub_le_iff_le_add,show m = min (a+δ) b by rfl]
      apply le_min
      · linarith
      · exact sub_le_self _ (by positivity)
    obtain ⟨L,pL,sL⟩ := pack_cell am (inter_subset_right (s := K))
      (comp.inter isCompact_Icc) (loc.subset inter_subset_left) ma
    obtain ⟨M,pM,sM⟩ := ih mb (inter_subset_right (s := K))
      (comp.inter isCompact_Icc) (loc.subset inter_subset_left) bm
    refine ⟨L++M,pL.append pM,?_⟩
    rw [closedCovered_append]
    intro x hx
    rcases le_total x m with h|h
    · exact Or.inl (sL ⟨hx,(sub hx).1,h⟩)
    · exact Or.inr (sM ⟨hx,h,(sub hx).2⟩)

theorem pack_open (hab : a ≤ b) (sub : K ⊆ Icc a b) (comp : IsCompact K)
    {V : Set ℝ} (op : IsOpen V) (inside : K ⊆ V) :
    ∃ L, Packed (fun l r => Icc l r ⊆ V) a b L ∧ K ⊆ closedCovered L := by
  obtain ⟨δ,hd,hδ⟩ := comp.exists_cthickening_subset_open op inside
  apply pack_chords hab sub comp hd
  intro l hl r _ _ h x hx
  apply hδ
  apply mem_cthickening_of_dist_le x l _ _ hl
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact (sub_le_sub hx.2 (le_refl l)).trans h

/-- Augment a prescribed packing by filling its complementary gaps.
Only the nonnegativity of the weight is needed. -/
theorem pack_fill {L : Family} {V : Set ℝ} (op : IsOpen V)
    (P : Packed (fun l r => Icc l r ⊆ V) a b L)
    (sub : K ⊆ Icc a b) (comp : IsCompact K) (inside : K ⊆ V)
    {w : ℝ → ℝ → ℝ} (hw : ∀ l r, l ≤ r → 0 ≤ w l r) :
    ∃ M, Packed (fun l r => Icc l r ⊆ V) a b M ∧
      K ⊆ closedCovered M ∧ weight w L ≤ weight w M := by
  induction L generalizing K a with
  | nil =>
    obtain ⟨M,Q,h⟩ := pack_open P.le sub comp op inside
    exact ⟨M,Q,h,Q.weight_nonneg hw⟩
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    obtain ⟨L,hL,hl⟩ := pack_open P.1 (inter_subset_right (s := K))
      (comp.inter isCompact_Icc) op (inter_subset_left.trans inside)
    obtain ⟨M,hM,hm,hg⟩ := ih P.2.2.2 (inter_subset_right (s := K))
      (comp.inter isCompact_Icc) (inter_subset_left.trans inside)
    refine ⟨L++(l,r)::M,hL.append (by rw [Packed]; exact ⟨le_rfl,P.2.1,P.2.2.1,hM⟩),?_,?_⟩
    · rw [closedCovered_append,closedCovered_cons]
      intro x hx
      rcases le_total x l with h|h
      · exact Or.inl (hl ⟨hx,(sub hx).1,h⟩)
      rcases le_total x r with m|m
      · exact Or.inr (Or.inl ⟨h,m⟩)
      · exact Or.inr (Or.inr (hm ⟨hx,m,(sub hx).2⟩))
    · rw [weight_append,weight_cons,weight_cons]
      linarith [hL.weight_nonneg hw]

theorem compact_loss (meas : MeasurableSet E) (fin : volume E ≠ ⊤) (hε : 0 < ε) :
    ∃ K ⊆ E, IsCompact K ∧ volume.real (E \ K) ≤ ε := by
  obtain ⟨K,hk,hc,h⟩ := meas.exists_isCompact_sdiff_lt fin (ENNReal.ofReal_pos.mpr hε).ne'
  exact ⟨K,hk,hc,(ENNReal.toReal_lt_of_lt_ofReal h).le⟩

/-- Joining compact pieces in two disjoint sets preserves a uniform
neighbourhood on which each chord has its required property. -/
theorem LocalChords.union (h : LocalChords C K δ) (hd : 0 < δ) (comp : IsCompact K)
    (ce : IsCompact E) (dis : Disjoint K E)
    (rel : ∀ l ∈ E, ∀ r ∈ E, C l r) :
    ∃ d > 0, LocalChords C (K ∪ E) d := by
  obtain ⟨r,hr,sd⟩ := comp.exists_cthickening_subset_open ce.isClosed.isOpen_compl
    (disjoint_left.mp dis)
  refine ⟨min δ r,lt_min hd hr,?_⟩
  intro l hl u hu le small
  have d : dist u l ≤ r := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    exact small.trans (min_le_right _ _)
  rcases hl with hl|hl <;> rcases hu with hu|hu
  · exact h l hl u hu le (small.trans (min_le_left _ _))
  · exact False.elim (sd (mem_cthickening_of_dist_le _ _ _ _ hl d) hu)
  · rw [dist_comm] at d
    exact False.elim (sd (mem_cthickening_of_dist_le _ _ _ _ hu d) hl)
  · exact rel l hl u hu

theorem loss_union {E F A B : Set ℝ} (fe : volume E ≠ ⊤) (ff : volume F ≠ ⊤) :
    volume.real ((E ∪ F) \ (A ∪ B)) ≤ volume.real (E \ A) + volume.real (F \ B) := by
  have l : (E ∪ F) \ (A ∪ B) ⊆ E \ A ∪ F \ B := by
    rintro x ⟨hx,hn⟩
    exact hx.imp (fun h => ⟨h,fun m => hn (Or.inl m)⟩) (fun h => ⟨h,fun m => hn (Or.inr m)⟩)
  exact (measureReal_mono l (measure_union_lt_top
    ((measure_mono sdiff_subset).trans_lt fe.lt_top)
    ((measure_mono sdiff_subset).trans_lt ff.lt_top)).ne).trans (measureReal_union_le _ _)

variable {D : ℕ → Set ℝ}

theorem compact_chords_finite (meas : MeasurableSet E) (fin : volume E ≠ ⊤)
    (hm : ∀ n, MeasurableSet (D n))
    (rel : ∀ n, ∀ l ∈ D n, ∀ r ∈ D n, C l r) (n : ℕ)
    (cov : E ⊆ accumulate D n) (he : 0 < ε) :
    ∃ K ⊆ E, IsCompact K ∧ volume.real (E \ K) ≤ ε ∧ ∃ d > 0, LocalChords C K d := by
  induction n generalizing E ε with
  | zero =>
    obtain ⟨A,hA,cA,bA⟩ := compact_loss meas fin he
    refine ⟨A,hA,cA,bA,1,one_pos,?_⟩
    rw [accumulate_zero_nat] at cov
    exact fun l hl r hr _ _ => rel _ _ (cov (hA hl)) _ (cov (hA hr))
  | succ n ih =>
    let F := D (n+1)
    rw [accumulate_succ] at cov
    have l : E \ F ⊆ accumulate D n := fun _ hx => (cov hx.1).resolve_right hx.2
    have f₁ : volume (E \ F) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset fin
    have f₂ : volume (E ∩ F) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left fin
    obtain ⟨A,hA,cA,bA,d,hd,loc⟩ := ih (meas.diff (hm _)) f₁ l (half_pos he)
    obtain ⟨B,hB,cB,bB⟩ := compact_loss (meas.inter (hm _)) f₂ (half_pos he)
    have dis : Disjoint A B := disjoint_left.mpr (fun _ ha hb => (hA ha).2 (hB hb).2)
    refine ⟨A ∪ B,union_subset (hA.trans sdiff_subset) (hB.trans inter_subset_left),
      cA.union cB,?_,loc.union hd cA cB dis (fun _ hl _ hr => rel _ _ (hB hl).2 _ (hB hr).2)⟩
    have m := loss_union (A := A) (B := B) f₁ f₂
    rw [sdiff_union_inter] at m
    linarith

theorem finite_losses {E : Set ℝ} (fin : volume E ≠ ⊤) (meas : MeasurableSet E)
    (hm : ∀ n, MeasurableSet (D n)) (cov : E ⊆ ⋃ n, D n) (he : 0 < ε) :
    ∃ n : ℕ, volume.real (E \ accumulate D n) ≤ ε := by
  let F n := E \ accumulate D n
  have am : ∀ n, MeasurableSet (accumulate D n) := by
    intro n
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))
  have mono : Antitone F := fun _ _ h _ hx => ⟨hx.1,fun k => hx.2 (monotone_accumulate h k)⟩
  have limit := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (meas.diff (am n)).nullMeasurableSet) mono
    ⟨0,measure_ne_top_of_subset sdiff_subset fin⟩
  have empty : ⋂ n, F n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := mem_iInter.mp hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cov (h 0).1)
    exact (h n).2 (subset_accumulate hn)
  rw [empty,measure_empty] at limit
  obtain ⟨n,hn⟩ := (limit.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  exact ⟨n,(ENNReal.toReal_lt_of_lt_ofReal hn).le⟩

theorem compact_chords (meas : MeasurableSet E) (fin : volume E ≠ ⊤)
    (hm : ∀ n, MeasurableSet (D n)) (rel : ∀ n, ∀ l ∈ D n, ∀ r ∈ D n, C l r)
    (cov : E ⊆ ⋃ n, D n) (he : 0 < ε) :
    ∃ K ⊆ E, IsCompact K ∧ volume.real (E \ K) ≤ ε ∧ ∃ d > 0, LocalChords C K d := by
  obtain ⟨n,hn⟩ := finite_losses fin meas hm cov (half_pos he)
  have am : MeasurableSet (accumulate D n) :=
    MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))
  have f₁ : volume (E \ accumulate D n) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset fin
  have f₂ : volume (E ∩ accumulate D n) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left fin
  obtain ⟨K,hK,cK,bK,loc⟩ :=
    compact_chords_finite (meas.inter am) f₂ hm rel n inter_subset_right (half_pos he)
  refine ⟨K,hK.trans inter_subset_left,cK,?_,loc⟩
  have m := loss_union (A := ∅) (B := K) f₁ f₂
  rw [sdiff_union_inter,empty_union,sdiff_empty] at m
  linarith

/-- The selected segments have endpoints in K and the same class.
Their open interiors miss at most ε of K. No separation of measurable
classes and no a priori disjointness of the cover are assumed. -/
theorem cover_packed (hab : a ≤ b) (sub : K ⊆ Icc a b)
    (meas : MeasurableSet K) {C : ℝ → ℝ → Prop} {D : ℕ → Set ℝ}
    (cov : K ⊆ ⋃ n, D n) (hm : ∀ n, MeasurableSet (D n))
    (rel : ∀ n, ∀ l ∈ D n, ∀ r ∈ D n, C l r) (he : 0 < ε) :
    ∃ L : Family, Packed (fun l r => C l r ∧ l ∈ K ∧ r ∈ K) a b L ∧
      volume.real (K \ covered L) ≤ ε := by
  have fin : volume K ≠ ⊤ := measure_ne_top_of_subset sub isCompact_Icc.measure_lt_top.ne
  obtain ⟨A,hA,cA,bA,d,hd,loc⟩ := compact_chords meas fin hm rel cov he
  have loc' : LocalChords (fun l r => C l r ∧ l ∈ K ∧ r ∈ K) A d :=
    fun l hl r hr le small => ⟨loc l hl r hr le small,hA hl,hA hr⟩
  obtain ⟨L,P,hL⟩ := pack_chords hab (hA.trans sub) cA hd loc'
  refine ⟨L,P,?_⟩
  have l : K \ covered L ⊆ K \ A ∪ (closedCovered L \ covered L) := by
    rintro x ⟨hx,hn⟩
    by_cases ha : x ∈ A
    · exact Or.inr ⟨hL ha,hn⟩
    · exact Or.inl ⟨hx,ha⟩
  have n : volume.real (closedCovered L \ covered L) = 0 := by
    rw [Measure.real,packed_closed_null,ENNReal.toReal_zero]
  have f : volume (K \ A ∪ (closedCovered L \ covered L)) ≠ ⊤ := by
    apply (measure_union_lt_top ((measure_mono sdiff_subset).trans_lt fin.lt_top) ?_).ne
    rw [packed_closed_null]
    exact ENNReal.zero_lt_top
  apply (measureReal_mono l f).trans
  exact (measureReal_union_le _ _).trans (by rw [n,add_zero]; exact bA)

end Crossings.Geometry
