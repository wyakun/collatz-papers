module

public import Records.Accumulated
public import Histories.FullRows
public import Histories.Accounting

/-! Identification of the two finite encodings and the masses on the actual odd integers. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Histories Rates

variable {n x t : ℕ} {c : ℝ}

lemma retained_iff : Starts.retained n 0 x ↔ Win n x := by
  have h (hx : x%2 = 1) := identify (Starts.path_actual hx n)
  refine ⟨fun ⟨hx,he,hl,_⟩ => ⟨hx,(h hx).2.2.trans he,hl.trans_eq (h hx).2.2.symm⟩,?_⟩
  intro hw
  refine ⟨hw.1,(h hw.1).2.2.symm.trans hw.2.1,hw.2.2.trans_eq (h hw.1).2.2,?_⟩
  rw [zero_mul,← (h hw.1).2.2]
  exact (sub_pos.mpr hw.2.2).le

theorem margin_eq (n x : ℕ) : Energy.margin n x = Histories.margin n x := by
  by_cases h : Win n x
  · obtain ⟨_,hg,hb⟩ := identify (Starts.path_actual h.1 n)
    rw [Energy.margin_eq (retained_iff.mpr h),Histories.margin,ite_eq_left h,jump,← hg,← hb,h.2.1]
  rw [Energy.margin_zero (mt retained_iff.mp h),Histories.margin,ite_eq_right h]

lemma term_eq (n x : ℕ) : Energy.term n x = score n x := by
  rw [record_score,Energy.term,margin_eq]

theorem old_eq (hn : 0 < n) : Energy.old n = labels n := by
  ext x
  rw [Energy.mem_old hn,retained_iff,displayed_iff]
  rfl

theorem balance_loss (hn : 0 < n) : Energy.oldLoss n = loss n := by
  rw [Energy.oldLoss,old_eq hn,loss]
  apply sum_congr rfl
  intro x hx
  rw [term_eq,term_eq,mass_eq hx]
  by_cases h : Win (n+1) x
  · rw [mass_eq (next_in hx h)]
  rw [mass_out (show x ∉ labels (n+1) from fun e => h (mem_labels.mp e).1),show score (n+1) x = 0 from ite_eq_right h]

def selected (n : ℕ) (c : ℝ) : Finset ℕ :=
  (labels n).filter fun x => c ≤ Histories.margin n x

lemma mem_selected : x ∈ selected n c ↔ x ∈ labels n ∧ c ≤ Histories.margin n x := mem_filter

@[simp] lemma selected_zero (n : ℕ) : selected n 0 = labels n := by
  ext x
  exact mem_selected.trans (and_iff_left_of_imp fun hx => (margin_bounds (mem_labels.mp hx).1).1.le)

theorem duration_slice (hn : 0 < n) (hc : 0 ≤ c) (t : ℕ) :
    (selected n c).filter (fun x => dur n x = t) = Energy.allStarts n t c := by
  ext x
  rw [mem_filter,mem_selected,displayed_iff,Energy.all_iff hn,← margin_eq]
  constructor
  · rintro ⟨⟨⟨hw,hx⟩,hm⟩,rfl⟩
    exact ⟨hx,(Energy.threshold (retained_iff.mpr hw)).mp hm,rfl⟩
  rintro ⟨hx,h,rfl⟩
  have hr := Starts.retained_mono h hc
  exact ⟨⟨⟨retained_iff.mp hr,hx⟩,(Energy.threshold hr).mpr h⟩,rfl⟩

theorem slice_count (hn : 0 < n) (hc : 0 ≤ c) (t : ℕ) :
    (((selected n c).filter (fun x => dur n x = t)).card:ℝ) = Band.number n t c := by
  rw [duration_slice hn hc,Energy.least_count hn]

end
end Collatz.Weights
