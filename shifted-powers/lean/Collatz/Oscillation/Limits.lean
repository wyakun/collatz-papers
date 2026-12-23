module

public import Collatz.Oscillation.Sides
public import Mathlib.Topology.Perfect

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

def limits (d : ℕ) := {x | MapClusterPt x atTop (ratio d)}

def values (d : ℕ) := curve d '' Set.Ioo 0 1

theorem subsequences (d : ℕ) (x : ℝ) :
    x ∈ limits d ↔ ∃ t : ℕ → ℕ, StrictMono t ∧ Tendsto (ratio d ∘ t) atTop (𝓝 x) :=
  ⟨fun h => MapClusterPt.tendsto_subseq h,by
    rintro ⟨t,ht,h⟩
    exact MapClusterPt.of_comp ht.tendsto_atTop h.mapClusterPt⟩

lemma cluster_transfer {f g : ℕ → ℝ}
    (h : Tendsto (fun i => f i - g i) atTop (𝓝 0)) (hh : MapClusterPt x atTop g) :
    MapClusterPt x atTop f := by
  obtain ⟨t,ht,hg⟩ := hh.tendsto_subseq
  have hs := (h.comp ht.tendsto_atTop).add hg
  simp only [Function.comp_def,sub_add_cancel,zero_add] at hs
  exact MapClusterPt.of_comp ht.tendsto_atTop hs.mapClusterPt

lemma cluster_left {f : ℕ → ℝ} {g : ℝ → ℝ}
    (h : Tendsto (fun t => f t - g (phase t)) atTop (𝓝 0))
    (hx : 0 < x) (hx' : x ≤ 1) (hl : Tendsto g (𝓝[≤] x) (𝓝 y)) :
    MapClusterPt y atTop f := by
  apply cluster_transfer h
  apply MapClusterPt.of_comp (tendsto_add_atTop_nat 1)
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨a,ha,hsub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp (hl hs)
  apply (frequent_turns (le_max_left 0 a) hx' (max_lt hx ha)).mono
  intro i hi
  exact hsub ⟨(le_max_right _ _).trans_lt hi.1,hi.2.le⟩

lemma cluster_right {f : ℕ → ℝ} {g : ℝ → ℝ}
    (h : Tendsto (fun t => f t - g (phase t)) atTop (𝓝 0))
    (hx : 0 ≤ x) (hx' : x < 1) (hl : Tendsto g (𝓝[>] x) (𝓝 y)) :
    MapClusterPt y atTop f := by
  apply cluster_transfer h
  apply MapClusterPt.of_comp (tendsto_add_atTop_nat 1)
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl hs)
  apply (frequent_turns hx (min_le_left 1 b) (lt_min hx' hb)).mono
  intro i hi
  exact hsub ⟨hi.1,hi.2.trans_le (min_le_right _ _)⟩

lemma values_in (hd : 2 ≤ d) : values d ⊆ limits d := by
  rintro _ ⟨v,hv,rfl⟩
  exact cluster_left (ratio_limit hd) hv.1 hv.2.le (curve_left hd v)

lemma limits_closed (d : ℕ) : IsClosed (limits d) := isClosed_setOfPred_clusterPt

theorem limits_eq (hd : 2 ≤ d) : limits d = closure (values d) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (values_in hd) (limits_closed d))
  intro x hx
  have he := (ratio_limit hd).neg
  simp only [neg_sub,neg_zero] at he
  obtain ⟨t,ht,h⟩ := (cluster_transfer he (show MapClusterPt x atTop (ratio d) from hx)).tendsto_subseq
  apply isClosed_closure.mem_of_tendsto h
  filter_upwards [ht.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
  exact subset_closure (show curve d (phase (t i)) ∈ values d from
    ⟨_,⟨phase_pos _,phase_lt_one hi⟩,rfl⟩)

lemma limits_bounds (hd : 2 ≤ d) :
    limits d ⊆ Set.Icc (base d) (ceiling d) := by
  rw [limits_eq hd]
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨x,_,rfl⟩
  exact curve_bounds hd x

theorem limits_compact (hd : 2 ≤ d) : IsCompact (limits d) :=
  isCompact_Icc.of_isClosed_subset (limits_closed d) (limits_bounds hd)

theorem limits_perfect (hd : 2 ≤ d) : Perfect (limits d) := by
  rw [limits_eq hd]
  apply Preperfect.perfect_closure
  rintro _ ⟨v,hv,rfl⟩
  rw [accPt_iff_frequently]
  intro h
  obtain ⟨a,ha,hs⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp ((curve_left hd _) h)
  obtain ⟨i,hi,hi'⟩ := tau_dense (le_max_left 0 a) hv.2.le (max_lt hv.1 ha)
  have hm : curve d (tau i) < curve d v :=
    curve_strict hd (Set.Ioo_subset_Icc_self (tau_mem _)) (Set.Ioo_subset_Icc_self hv) hi'
  exact hs ⟨(le_max_right _ _).trans_lt hi,hi'.le⟩ ⟨hm.ne,⟨_,tau_mem _,rfl⟩⟩

theorem limits_endpoints (hd : 2 ≤ d) :
    base d ∈ limits d ∧ ceiling d ∈ limits d := by
  refine ⟨cluster_right (ratio_limit hd) le_rfl zero_lt_one (jump_total hd).1,?_⟩
  rw [← curve_one]
  exact cluster_left (ratio_limit hd) zero_lt_one le_rfl (curve_left hd 1)

theorem limit_pair (hd : 2 ≤ d) (i : ℕ) :
    curve d (tau i) ∈ limits d ∧ curve d (tau i) + jumps d i ∈ limits d :=
  ⟨values_in hd ⟨_,tau_mem _,rfl⟩,cluster_right (ratio_limit hd)
    (tau_mem i).1.le (tau_mem i).2 (curve_right hd i)⟩

theorem missing_gap (hd : 2 ≤ d) (i : ℕ) :
    limits d ⊆ Set.Iic (curve d (tau i)) ∪ Set.Ici (curve d (tau i) + jumps d i) := by
  rw [limits_eq hd]
  apply closure_minimal _ (isClosed_Iic.union isClosed_Ici)
  rintro _ ⟨v,_,rfl⟩
  exact (le_or_gt v (tau i)).imp (fun h => curve_mono hd h) (gap_le hd)

theorem distinct_limits (hd : 2 ≤ d) (i : ℕ) :
    (∃ a b, a < b ∧ a ∈ limits d ∧ b ∈ limits d) ∧
    (∃ a b, a < b ∧ MapClusterPt a atTop (scaled d) ∧ MapClusterPt b atTop (scaled d)) := by
  have hp := jumps_pos hd i
  exact ⟨⟨_,_,lt_add_of_pos_right _ hp,limit_pair hd i⟩,
    ⟨_,_,lt_add_of_pos_right _ (mul_pos (highCurve_pos hd _) hp),
      cluster_left (scaled_survival hd) (tau_mem i).1 (tau_mem i).2.le (profile_left hd _),
      cluster_right (scaled_survival hd) (tau_mem i).1.le (tau_mem i).2 (profile_right hd _)⟩⟩

end

end Collatz.Oscillation
