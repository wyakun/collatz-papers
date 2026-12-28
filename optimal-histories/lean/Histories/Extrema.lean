module

public import Histories.Ones
public import Histories.Observed

/-! The two finite extrema equal the extrema over all odd starts, without a representative restriction. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def other (n : ℕ) := (labels n).erase 1
def least (n : ℕ) := minOrZero (other n)
def peakLabel (n : ℕ) := if h : (other n).Nonempty then
  (exists_max_image (other n) (score n) h).choose else 0
def peak (n : ℕ) := score n (peakLabel n)
def largest (n : ℕ) := exp (peak n)
def factor (n y : ℕ) : ℝ := ((y:ℝ) - table (n-1) y)/(y - table n y)

lemma mem_other : x ∈ other n ↔ 1 < x ∧ x ∈ labels n := by
  rw [other,mem_erase]
  constructor
  · rintro ⟨hne,hx⟩
    have := (mem_labels.mp hx).1.1
    exact ⟨by omega,hx⟩
  exact fun h => ⟨h.1.ne',h.2⟩

lemma ones_other (hn : 0 < n) : onesStart n ∈ other n :=
  mem_other.mpr ⟨ones_gt hn,ones_label hn⟩

lemma other_nonempty (hn : 0 < n) : (other n).Nonempty := ⟨_,ones_other hn⟩

lemma least_mem (hn : 0 < n) : least n ∈ other n := by
  rw [least,minOrZero,dite_eq_left (other_nonempty hn)]
  exact min'_mem _ _

lemma least_gt (hn : 0 < n) : 1 < least n := (mem_other.mp (least_mem hn)).1

lemma least_wins (hn : 0 < n) : Win n (least n) :=
  (mem_labels.mp (mem_other.mp (least_mem hn)).2).1

lemma least_le (h : x ∈ other n) : least n ≤ x := by
  rw [least,minOrZero,dite_eq_left (show (other n).Nonempty from ⟨x,h⟩)]
  exact min'_le _ _ h

lemma peak_spec (hn : 0 < n) :
    peakLabel n ∈ other n ∧ ∀ z ∈ other n, score n z ≤ peak n := by
  rw [peak,peakLabel,dite_eq_left (other_nonempty hn)]
  exact (exists_max_image (other n) (score n) (other_nonempty hn)).choose_spec

lemma peak_gt (hn : 0 < n) : 1 < peakLabel n :=
  (mem_other.mp (peak_spec hn).1).1

lemma peak_wins (hn : 0 < n) : Win n (peakLabel n) :=
  (mem_labels.mp (mem_other.mp (peak_spec hn).1).2).1

lemma peak_pos (hn : 0 < n) : 0 < peak n := score_pos.mpr (peak_wins hn)

theorem least_actual (hx : 1 < x) (hw : Win n x) : least n ≤ x := by
  by_cases h : x ∈ labels n
  · exact least_le (mem_other.mpr ⟨hx,h⟩)
  exact (least_le (ones_other hw.depth)).trans (outside_large hw h).le

theorem peak_actual (hn : 0 < n) (hx : 1 < x) : score n x ≤ peak n := by
  by_cases h : x ∈ labels n
  · exact (peak_spec hn).2 _ (mem_other.mpr ⟨hx,h⟩)
  by_cases hw : Win n x
  · refine le_trans ?_ ((peak_spec hn).2 _ (ones_other hn))
    rw [ones_score hn]
    exact (score_le _ _).trans (toll_anti (nat_pos (ones_win hn).1) (outside_large hw h).le)
  rw [score,ite_eq_right hw]
  exact (peak_pos hn).le

theorem least_isLeast (hn : 0 < n) :
    IsLeast {x | 1 < x ∧ 0 < score n x} (least n) :=
  ⟨⟨least_gt hn,score_pos.mpr (least_wins hn)⟩,
    fun _ h => least_actual h.1 (score_pos.mp h.2)⟩

theorem peak_isGreatest (hn : 0 < n) :
    IsGreatest {a | ∃ x, 1 < x ∧ score n x = a} (peak n) := by
  refine ⟨⟨peakLabel n,peak_gt hn,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact peak_actual hn hx

lemma peak_le (hn : 0 < n) : peak n ≤ toll (least n) :=
  (score_le _ _).trans (toll_anti (nat_pos (least_wins hn).1) (least_le (peak_spec hn).1))

lemma factor_eq (hy : y%2 = 1) (n : ℕ) : factor n y = exp (inc n y) := by
  rw [inc_eq hy,exp_log (div_pos (sub_pos.mpr (table_lt hy _)) (sub_pos.mpr (table_lt hy _)))]
  rfl

theorem largest_isGreatest (hn : 0 < n) :
    IsGreatest {a | ∃ y ∈ rows n, 1 < y ∧ factor n y = a} (largest n) := by
  constructor
  · have hw := peak_wins hn
    have hy := (mem_active.mp (mem_labels'.mp (mem_other.mp (peak_spec hn).1).2).2).1
    have hne : U^[n] (peakLabel n) ≠ 1 := fun e => (peak_gt hn).ne' (only_one hw e)
    have ho := (mem_rows.mp hy).2
    exact ⟨_,hy,by omega,by rw [factor_eq ho,largest,peak,hw.score_eq]⟩
  rintro _ ⟨y,hy,hgt,rfl⟩
  have ho := (mem_rows.mp hy).2
  rw [factor_eq ho,largest,exp_le_exp]
  by_cases h : 0 < inc n y
  · obtain ⟨x,hw,rfl⟩ := row_exists ho h
    have hne : x ≠ 1 := by rintro rfl; simp at hgt
    have hx := hw.1
    rw [← hw.score_eq]
    exact peak_actual hn (by omega)
  exact (not_lt.mp h).trans (peak_pos hn).le

theorem largest_bounds (hn : 0 < n) :
    1 < largest n ∧ largest n ≤ 1 + 1/(3*(least n:ℝ)) := by
  refine ⟨one_lt_exp_iff.mpr (peak_pos hn),?_⟩
  have h := exp_le_exp.mpr (peak_le hn)
  rwa [toll,exp_log (by positivity)] at h

theorem least_mono (hn : 0 < n) (hk : n ≤ k) : least n ≤ least k :=
  least_actual (least_gt (hn.trans_le hk))
    (win_prefix_le (least_wins (hn.trans_le hk)) hn hk)

theorem peak_anti (hn : 0 < n) (hk : n ≤ k) : peak k ≤ peak n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (score_anti hn d _).trans (peak_actual hn (peak_gt (by omega)))

theorem largest_anti (hn : 0 < n) (hk : n ≤ k) : largest k ≤ largest n :=
  exp_le_exp.mpr (peak_anti hn hk)

end
end Collatz.Histories
