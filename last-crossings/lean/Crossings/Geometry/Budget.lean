module
public import Crossings.Geometry.Gain
public import Crossings.Geometry.Glue
public import Crossings.Geometry.Packing

/-! Pulling the simultaneous time estimate back to the level axis. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {C S : ℝ → ℝ → Prop} {a b δ : ℝ} {L : Family}

/-- Shorten an enclosing interval until its right endpoint belongs to
the given set. The left endpoint suffices for the empty list. -/
theorem Packed.shrink {A : Set ℝ} (P : Packed C a b L) (ha : a ∈ A)
    (endpoints : ∀ i ∈ L, i.2 ∈ A) :
    ∃ v ∈ A, v ≤ b ∧ Packed C a v L := by
  induction L generalizing a with
  | nil => exact ⟨a,ha,P.le,le_refl _⟩
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    obtain ⟨v,hv,hb,hL⟩ := ih P.2.2.2 (endpoints _ List.mem_cons_self)
      (fun i hi => endpoints i (List.mem_cons_of_mem _ hi))
    exact ⟨v,hv,hb,P.1,P.2.1,P.2.2.1,hL⟩

namespace Window
variable (W : Window U H J x)
include W

/-- The allowance for the discarded intervals. δ is the initial
discount, zero in general and h₀ in the odd-unit refinement. -/
def LevelCost (S : ℝ → ℝ → Prop) (δ : ℝ) : Prop :=
  ∀ (a b : ℝ), W.h₀ ≤ a → a ≤ b → b ≤ W.θ →
    ∀ L, Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L →
      len L + Real.log 2 * len (mapped W.q L) ≤ b-δ

def Link (S C : ℝ → ℝ → Prop) : Prop :=
  ∀ c d, c ≤ d → Icc c d ⊆ W.removed S → C (W.q c) (W.q d)

theorem q_gaps {a b : ℝ} (ha : a ∈ W.band) (hb : b ∈ W.band)
    (P : Packed (fun c d => c ∈ W.band ∧ d ∈ W.band) a b L) :
    gaps W.p (W.q a) (W.q b) (mapped W.q L) = b-a-len L := by
  induction L generalizing a with
  | nil =>
    rw [mapped_nil,gaps,W.p_q hb,W.low_q ha (W.q_mono P.le) (W.q_mem b).2]
    simp
  | cons p L ih =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    rw [mapped_cons,gaps,W.p_q P.2.2.1.1,W.low_q ha (W.q_mono P.1) (W.q_mem l).2,
      ih P.2.2.1.2 P.2.2.2,len_cons]
    ring

theorem levelCost_of_start {z : ℝ → ℝ} (budget : Budget W.p W.T C z)
    (link : W.Link S C) (small : δ ≤ W.h₀)
    (start : ∀ l ∈ W.band, ∀ v ∈ W.band, l ≤ v →
      ∃ t, 0 ≤ t ∧ t ≤ W.q l ∧ 0 < low W.p t (W.q v) ∧
        z t + δ ≤ low W.p t (W.q l)) :
    W.LevelCost S δ := by
  intro a b ha hab _ L P
  cases L with
  | nil =>
    simp only [mapped_nil,len_nil,mul_zero,add_zero]
    exact sub_nonneg.mpr (small.trans (ha.trans hab))
  | cons p L =>
    obtain ⟨l,r⟩ := p
    rw [Packed] at P
    have hl := W.removed_subset S (P.2.2.1 (left_mem_Icc.mpr P.2.1)).1
    have hr := W.removed_subset S (P.2.2.1 (right_mem_Icc.mpr P.2.1)).1
    obtain ⟨v,hv,hvb,Q⟩ := P.2.2.2.shrink hr (by
      intro i hi
      have m := P.2.2.2.mem hi
      exact W.removed_subset S (m.2.2.2 (right_mem_Icc.mpr m.2.1)).1)
    obtain ⟨t,ht,hq,hm,hz⟩ := start l hl v hv (P.2.1.trans Q.le)
    have Q' : Packed (fun c d => c ∈ W.band ∧ d ∈ W.band) r v L := by
      apply Q.mono
      intro c d _ h _ sub
      have hs := sub.trans (inter_subset_left.trans (W.removed_subset S))
      exact ⟨hs (left_mem_Icc.mpr h),hs (right_mem_Icc.mpr h)⟩
    have map : Packed C t (W.q v) (mapped W.q ((l,r)::L)) := by
      rw [mapped_cons,Packed]
      refine ⟨hq,W.q_mono P.2.1,link _ _ P.2.1 (P.2.2.1.trans inter_subset_left),?_⟩
      exact Q.map W.q_mono (fun c d h sub => link c d h (sub.trans inter_subset_left))
    have sum := budget t (W.q v) ht map.le (W.q_mem v).2 hm _ map
    rw [mapped_cons,gaps,W.p_q hl,W.q_gaps hr hv Q'] at sum
    rw [len_cons,mapped_cons]
    linarith

theorem levelCost (budget : Budget W.p W.T C W.p) (link : W.Link S C) :
    W.LevelCost S 0 := by
  refine W.levelCost_of_start budget link W.h₀_nonneg ?_
  intro l hl v _ hv
  refine ⟨W.q l,(W.q_mem l).1,le_rfl,?_,?_⟩
  · rw [W.low_q hl (W.q_mono hv) (W.q_mem v).2]
    exact W.band_pos hl
  · rw [low_const,add_zero]

theorem levelCost_discount {z : ℝ → ℝ} (budget : Budget W.p W.T C z)
    (link : W.Link S C) (pos : 0 < W.h₀) (zero : z 0 = 0) :
    W.LevelCost S W.h₀ := by
  refine W.levelCost_of_start budget link le_rfl ?_
  intro l _ v _ _
  refine ⟨0,le_rfl,(W.q_mem l).1,?_,?_⟩
  · exact pos.trans_le (low_mono W.p_cont le_rfl (W.q_mem v).1 (W.q_mem v).2)
  · rw [zero,zero_add]
    exact low_mono W.p_cont le_rfl (W.q_mem l).1 (W.q_mem l).2

theorem e_sum (P : Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L) :
    gamma * (len L + Real.log 2 * weight W.e L) =
      (gamma-1) * (len L + Real.log 2 * len (mapped W.q L)) := by
  suffices ∀ u, Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) u b L →
      gamma * (len L + Real.log 2 * weight W.e L) =
        (gamma-1) * (len L + Real.log 2 * len (mapped W.q L)) from this a P
  clear P
  induction L with
  | nil => simp
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    intro u P
    rw [Packed] at P
    have h := P.2.2.1.trans (inter_subset_left.trans (W.removed_subset S))
    have g := W.e_gain (h (left_mem_Icc.mpr P.2.1)) (h (right_mem_Icc.mpr P.2.1)) P.2.1
    rw [mapped_cons,len_cons,len_cons,weight_cons]
    linarith [ih _ P.2.2.2]

def Speed (S : ℝ → ℝ → Prop) (σ : ℝ) : Prop :=
  ∀ c d, c < d → Icc c d ⊆ W.removed S →
    d-c ≤ (σ-1)*(W.q d-W.q c)*Real.log 2

theorem speed_sum {σ : ℝ} (speed : W.Speed S σ)
    (P : Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L) :
    σ * len L ≤ (σ-1)*(len L + Real.log 2 * len (mapped W.q L)) := by
  suffices ∀ u, Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) u b L →
      σ * len L ≤ (σ-1)*(len L + Real.log 2 * len (mapped W.q L)) from this a P
  clear P
  induction L with
  | nil => simp
  | cons p _ ih =>
    obtain ⟨l,r⟩ := p
    intro u P
    rw [Packed] at P
    have h : r-l ≤ (σ-1)*(W.q r-W.q l)*Real.log 2 := by
      rcases P.2.1.eq_or_lt with rfl|le
      · simp
      · exact speed _ _ le (P.2.2.1.trans inter_subset_left)
    rw [mapped_cons,len_cons,len_cons]
    linarith [ih _ P.2.2.2]

end Window
end Crossings.Geometry
