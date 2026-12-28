module
public import Crossings.Finite.MarkerField
public import Crossings.Finite.Minimum

/-! Compact sets of normalized limits of failing dates.
A grid bound on their complements controls the weight of the dates
outside any fixed family of selected intervals. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}
    {D : ℕ → Finset ℕ} {L : Family} {Q : ℝ → ℝ → Prop}

def cluster (U : Ultrafilter ℕ) (H : ℕ → ℝ) (D : ℕ → Finset ℕ) : Set ℝ :=
  {t | ∃ i : ℕ → ℕ, (∀ᶠ n in (U : Filter ℕ), i n ∈ D n) ∧ Lim U H i t}

theorem cluster_closed (cof : (U : Filter ℕ) ≤ atTop) (H : ℕ → ℝ) (D : ℕ → Finset ℕ) :
    IsClosed (cluster U H D) := by
  apply isClosed_of_closure_subset
  intro t ht
  have e (l : ℕ) : ∀ᶠ n in (U : Filter ℕ),
      ∃ i ∈ D n, dist ((i:ℝ)/H n) t < sequenceTolerance l := by
    obtain ⟨y,⟨i,hi,lim⟩,dy⟩ := Metric.mem_closure_iff.mp ht _ (tolerance_pos l)
    rw [dist_comm] at dy
    filter_upwards [hi,(lim.dist (tendsto_const_nhds (x:=t))).eventually
      (gt_mem_nhds dy)] with n hn hl
    exact ⟨_,hn,hl⟩
  obtain ⟨l,tL,hl⟩ := diagonal cof e
  obtain ⟨i,hi⟩ := select_eventually hl
  refine ⟨i,hi.mono (fun _ h => h.1),tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact Tendsto.squeeze' tendsto_const_nhds ((tolerance_lim (le_refl atTop)).comp tL)
    (Eventually.of_forall fun _ => dist_nonneg) (hi.mono fun _ h => h.2.le)

variable (W : Window U H J x)
    (sub : ∀ᶠ n in (U : Filter ℕ), D n ⊆ Finset.range (J n))
include W sub

theorem cluster_sub : cluster U H D ⊆ Set.Icc 0 W.T := by
  rintro t ⟨i,hi,lim⟩
  exact W.lim_mem ((hi.and sub).mono fun _ h => (mem_range.mp (h.2 h.1)).le) lim

theorem cluster_compact : IsCompact (cluster U H D) :=
  isCompact_Icc.of_isClosed_subset (cluster_closed W.cofinal H D) (cluster_sub W sub)

theorem cluster_count {E : Set ℝ} (meas : MeasurableSet E) (fin : volume E ≠ ⊤)
    (bound : cluster U H D ⊆ E) {r : ℝ} (lt : volume.real E < r) :
    ∀ᶠ n in (U : Filter ℕ), ((D n).card:ℝ)/H n < r := by
  let T (n : ℕ) := Finset.range (J n) \ D n
  let S := Set.Ioo 0 W.T \ E
  let δ := (r-volume.real E)/3
  have g : 0 < δ := by unfold δ; linarith
  have fin' : volume (Set.Ioo 0 W.T) ≠ ⊤ := by simp [Real.volume_Ioo]
  have len : W.T-volume.real E-δ < volume.real S := by
    have l := le_measureReal_sdiff (μ:=volume) (s₁:=Set.Ioo 0 W.T) fin
    rw [Real.volume_real_Ioo_of_le W.T_nonneg,sub_zero] at l
    exact (sub_lt_self _ g).trans_le l
  have h := grid_one (T:=T) W.grow (measurableSet_Ioo.diff meas)
    (measure_ne_top_of_subset Set.sdiff_subset fin') (fun _ m => m.1.1.le)
    (fun y hy i lim => by
      have no : ¬ ∀ᶠ n in (U : Filter ℕ), i n ∈ D n :=
        fun m => hy.2 (bound ⟨i,m,lim⟩)
      filter_upwards [(not_eventually.mp no).eventually,W.lim_lt lim W.duration hy.1.2]
        with n ne m
      exact mem_sdiff.mpr ⟨mem_range.mpr m,ne⟩) len
  filter_upwards [h,sub,W.duration.eventually (gt_mem_nhds
    (show W.T < W.T+δ by linarith))] with n a s b
  unfold T at a
  rw [card_sdiff_of_subset s,Nat.cast_sub (card_le_card s),card_range,sub_div] at a
  change (J n:ℝ) / H n < W.T+δ at b
  unfold δ at a b
  linarith

omit sub in
def cells (W : Window U H J x) (n : ℕ) : Family → Finset ℕ
  | [] => ∅
  | (l,r)::L => Finset.Ico (W.date l n) (W.date r n) ∪ cells W n L

omit sub in
theorem cells_mem (n : ℕ) {l r : ℝ} (h : (l,r) ∈ L) {i : ℕ}
    (hi : W.date l n ≤ i ∧ i < W.date r n) : i ∈ cells W n L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    rw [cells,mem_union]
    rcases List.mem_cons.mp h with h|h
    · cases h
      exact Or.inl (mem_Ico.mpr hi)
    · exact Or.inr (ih h)

omit sub in
theorem cells_event (pack : Packed Q 0 W.T L) {t : ℝ} (mem : t ∈ covered L)
    {i : ℕ → ℕ} (lim : Lim U H i t) :
    ∀ᶠ n in (U : Filter ℕ), i n ∈ cells W n L := by
  obtain ⟨⟨l,r⟩,h,lt⟩ := Set.mem_iUnion₂.mp mem
  obtain ⟨a,b,c,_⟩ := pack.mem h
  have hl := W.date_lim (t:=l) ⟨a,b.trans c⟩
  have hr := W.date_lim (t:=r) ⟨a.trans b,c⟩
  filter_upwards [W.lim_lt hl lim lt.1,W.lim_lt lim hr lt.2] with n li ir
  exact cells_mem W n h ⟨li.le,ir⟩

theorem residual_count (pack : Packed Q 0 W.T L) {r : ℝ}
    (small : volume.real (cluster U H D \ covered L) < r) :
    ∀ᶠ n in (U : Filter ℕ), ((D n \ cells W n L).card:ℝ)/H n < r := by
  have sub' := sub.mono fun n a => (sdiff_subset (t:=cells W n L)).trans a
  apply cluster_count W sub'
    ((cluster_closed W.cofinal H D).measurableSet.diff (isOpen_covered L).measurableSet)
    (measure_ne_top_of_subset Set.sdiff_subset (cluster_compact W sub).measure_lt_top.ne) _ small
  rintro t ⟨i,hi,lim⟩
  refine ⟨⟨i,hi.mono (fun _ m => (mem_sdiff.mp m).1),lim⟩,?_⟩
  intro ht
  obtain ⟨_,a,b⟩ := (hi.and (cells_event W pack ht lim)).exists
  exact (mem_sdiff.mp a).2 b

theorem PointLaw.cluster_cover (law : PointLaw) {k s : ℕ} {C : Format}
    {B : ℕ → Finset ℂ} {h : ℕ → ℝ} {o : ℕ → Point}
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (tiny : Tendsto (fun n => h n / H n) U (𝓝 0))
    (nz : ∀ᶠ n in (U : Filter ℕ), (o n).x ≠ 0)
    (bad : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ D n,
      Mark k C (B n) (h n) (rebase (o n) (shortcut (x n) i))) :
    ∃ Q, Budget W.p W.T Q W.p ∧ ClassCover Q (cluster U H D) := by
  obtain ⟨Q,E,bud,⟨F,ef,m,c⟩,avoid⟩ := law.not_mark W k C sizeB tiny nz
  refine ⟨Q,bud,F,?_,m,c⟩
  rintro t ⟨i,hi,lim⟩
  apply ef
  by_contra ne
  have le := (hi.and sub).mono fun _ h => (mem_range.mp (h.2 h.1)).le
  have no := avoid t (W.lim_mem le lim) ne i le lim
  obtain ⟨_,a,b,d⟩ := (no.and (hi.and bad)).exists
  exact a (d _ b)


end Finite
end Crossings
