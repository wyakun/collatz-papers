module

public import Collatz.Oscillation.Limits

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ε l r : ℝ} {s : Finset ℕ}

/-- Closed intervals [a,a+ε], recorded by their left endpoints. -/
def Covers (K : Set ℝ) (ε : ℝ) (S : Finset ℝ) :=
  ∀ x ∈ K, ∃ a ∈ S, x ∈ Set.Icc a (a+ε)

def number (K : Set ℝ) (ε : ℝ) :=
  sInf {n : ℕ | ∃ S : Finset ℝ, Covers K ε S ∧ S.card = n}

lemma segment (he : 0 < ε) (hl : l ≤ r) :
    ∃ S : Finset ℝ, Covers (Set.Icc l r) ε S ∧
      (S.card:ℝ) * ε ≤ ε + (r-l) := by
  let N := ⌊(r-l)/ε⌋₊
  let g := fun i : ℕ => l + i*ε
  refine ⟨(range (N+1)).image g,?_,?_⟩
  · intro x hx
    let i := ⌊(x-l)/ε⌋₊
    have h₁ : (i:ℝ)*ε ≤ x-l :=
      (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) he.le))
    have h₂ : x-l < ((i:ℝ)+1)*ε := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
    have hi : i ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) he.le)))
    exact ⟨g i,mem_image_of_mem g hi,by
      unfold g
      constructor <;> linarith⟩
  have h : (N:ℝ)*ε ≤ r-l :=
    (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) he.le))
  have hc : ((range (N+1)).image g).card ≤ N+1 := card_image_le.trans_eq (card_range _)
  have hk := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) he.le
  push_cast at hk
  linarith

lemma gap_order (hd : 2 ≤ d) {i j : ℕ} (h : tau i < tau j) :
    curve d (tau i) + jumps d i ≤ curve d (tau j) := gap_le hd h

theorem remove_gaps (hd : 2 ≤ d) (he : 0 < ε)
    (hl : l ≤ r) (hs : ∀ i ∈ s, l ≤ curve d (tau i) ∧ curve d (tau i) + jumps d i ≤ r) :
    ∃ S : Finset ℝ, Covers (limits d ∩ Set.Icc l r) ε S ∧
      (S.card:ℝ)*ε ≤ ((s.card:ℝ)+1)*ε + (r-l) - ∑ i ∈ s, jumps d i := by
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · obtain ⟨S,hS,hc⟩ := segment he hl
      exact ⟨S,fun x hx => hS x hx.2,by simpa using hc⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image s tau hne
    obtain ⟨L,hL,hL'⟩ := segment he (hs i hi).1
    have hv (j) (hj : j ∈ s.erase i) :
        curve d (tau i) + jumps d i ≤ curve d (tau j) ∧
        curve d (tau j) + jumps d j ≤ r := by
      obtain ⟨hj',hj⟩ := mem_erase.mp hj
      exact ⟨gap_order hd (lt_of_le_of_ne (hm j hj) (fun h => hj' (tau_injective h.symm))),
        (hs j hj).2⟩
    obtain ⟨R,hR,hR'⟩ := ih _ (erase_ssubset hi) (hs i hi).2 hv
    refine ⟨L ∪ R,?_,?_⟩
    · intro x hx
      rcases missing_gap hd i hx.1 with h|h
      · obtain ⟨a,ha,ha'⟩ := hL x ⟨hx.2.1,h⟩
        exact ⟨a,mem_union_left _ ha,ha'⟩
      obtain ⟨a,ha,ha'⟩ := hR x ⟨hx.1,h,hx.2.2⟩
      exact ⟨a,mem_union_right _ ha,ha'⟩
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_union_le L R)) he.le
    rw [← card_erase_add_one hi,← sum_erase_add _ _ hi]
    push_cast at hu ⊢
    linarith

lemma cover_exists (hd : 2 ≤ d) (he : 0 < ε) :
    ∃ S : Finset ℝ, Covers (limits d) ε S ∧ S.card = number (limits d) ε := by
  have hh := limits_bounds hd (limits_endpoints hd).1
  obtain ⟨S,hS,_⟩ := segment he hh.2
  exact Nat.sInf_mem (s := {n : ℕ | ∃ S : Finset ℝ, Covers (limits d) ε S ∧ S.card = n})
    ⟨S.card,S,fun x hx => hS x (limits_bounds hd hx),rfl⟩

lemma lower_number (hd : 2 ≤ d) (he : 0 < ε)
    (hs : ∀ i ∈ s, ε < jumps d i) : s.card ≤ number (limits d) ε := by
  obtain ⟨S,hS,heq⟩ := cover_exists hd he
  have hh (i : ℕ) := hS _ (limit_pair hd i).1
  choose a ha hm using hh
  rw [← heq]
  refine card_le_card_of_injOn a (fun i _ => ha i) ?_
  intro i hi j hj eq
  apply tau_injective
  rcases lt_trichotomy (tau i) (tau j) with h|h|h
  · linarith [(hm i).1,(hm j).2,gap_order hd h,hs i hi]
  · exact h
  linarith [(hm i).2,(hm j).1,gap_order hd h,hs j hj]

lemma upper_number (hd : 2 ≤ d) (he : 0 < ε) (M : ℕ) :
    (number (limits d) ε:ℝ) * ε ≤ ((M:ℝ)+1)*ε + ∑' i, jumps d (i+M) := by
  have hh := limits_bounds hd (limits_endpoints hd).1
  obtain ⟨S,hS,hc⟩ := remove_gaps hd he (s := range M) hh.2
    (fun i _ => ⟨(limits_bounds hd (limit_pair hd i).1).1,(limits_bounds hd (limit_pair hd i).2).2⟩)
  have hu : number (limits d) ε ≤ S.card :=
    Nat.sInf_le (s := {n : ℕ | ∃ S : Finset ℝ, Covers (limits d) ε S ∧ S.card = n})
      ⟨S,fun x hx => hS x ⟨hx,limits_bounds hd hx⟩,rfl⟩
  rw [card_range] at hc
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) he.le).trans (hc.trans ?_)
  linarith [(jumps_sum hd).sum_add_tsum_nat_add M,(jump_total hd).2.2]

lemma volume_cover {K : Set ℝ} {S : Finset ℝ} (h : Covers K ε S) (he : 0 < ε) :
    volume.real K ≤ S.card * ε := by
  let f := fun a : ℝ => Set.Icc a (a+ε)
  have hm : K ⊆ ⋃ a ∈ S, f a := by
    intro x hx
    obtain ⟨a,ha,hy⟩ := h x hx
    exact Set.mem_iUnion₂.mpr ⟨a,ha,hy⟩
  have hf : IsCompact (⋃ a ∈ S, f a) :=
    S.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
  refine (measureReal_mono hm hf.measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le S f).trans_eq ?_)
  simp [f,Real.volume_real_Icc,max_eq_left he.le]

theorem limits_null (hd : 2 ≤ d) : volume (limits d) = 0 := by
  rw [← measureReal_eq_zero_iff (limits_compact hd).measure_lt_top.ne]
  refine le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto (tendsto_sum_nat_add (jumps d))
  apply Eventually.of_forall
  intro M
  let h : Tendsto (fun x => ((M:ℝ)+1)*x + ∑' i, jumps d (i+M))
      (𝓝[>] 0) (𝓝 (∑' i, jumps d (i+M))) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht.const_mul ((M:ℝ)+1)).add_const (∑' i, jumps d (i+M))
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨S,hS,hc⟩ := cover_exists hd he
  exact (volume_cover hS he).trans (by rw [hc]; exact upper_number hd he M)

end

end Collatz.Oscillation
