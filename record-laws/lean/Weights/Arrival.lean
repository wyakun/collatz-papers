module

public import Weights.Left
public import Histories.Stability

/-! First appearances, the score at entry, and the relation between numerical size and depth. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
variable {x n m : ℕ}

def occurs (x : ℕ) := ∃ n, x ∈ labels n
def arrival (x : ℕ) : ℕ := if h : occurs x then Nat.find h else 0
def peak (x : ℕ) := mass (arrival x) x

lemma arrival_mem (h : occurs x) : x ∈ labels (arrival x) := by
  rw [arrival,dite_eq_left h]
  exact Nat.find_spec h

lemma arrival_pos (h : occurs x) : 0 < arrival x := (mem_labels.mp (arrival_mem h)).1.depth

lemma arrival_le (h : x ∈ labels n) : arrival x ≤ n := by
  have hh : occurs x := ⟨_,h⟩
  rw [arrival,dite_eq_left hh]
  exact Nat.find_min' hh h

lemma arrival_fresh (h : occurs x) : x ∈ fresh (arrival x - 1) := by
  have hn := arrival_pos h
  rw [fresh,Nat.sub_add_cancel hn,Finset.mem_sdiff]
  exact ⟨arrival_mem h,fun hh => by have := arrival_le hh; omega⟩

lemma fresh_arrival (h : x ∈ fresh n) : arrival x = n+1 := by
  obtain ⟨hh,he⟩ := Finset.mem_sdiff.mp h
  have ht := arrival_le hh
  exact le_antisymm ht (Nat.lt_of_not_ge fun hc =>
    he (label_interval (arrival_mem ⟨_,hh⟩) hh hc (by omega)))

lemma peak_at (h : x ∈ fresh n) : peak x = score (n+1) x := by
  rw [peak,fresh_arrival h,mass_eq (Finset.mem_sdiff.mp h).1]

lemma peak_nn (x : ℕ) : 0 ≤ peak x := mass_nn _ _
lemma peak_pos : 0 < peak x ↔ occurs x :=
  ⟨fun h => ⟨_,mass_pos.mp h⟩,fun h => mass_pos.mpr (arrival_mem h)⟩

lemma peak_le (x : ℕ) : peak x ≤ 1/(3*x:ℝ) :=
  ((mass_le _ _).trans (score_le _ _)).trans (Histories.toll_le x)

lemma mass_peak (n x : ℕ) : mass n x ≤ peak x := by
  by_cases h : x ∈ labels n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (arrival_le h)
    rw [peak,mass_eq (arrival_mem ⟨_,h⟩),mass_eq h,hk]
    exact score_anti (arrival_pos ⟨_,h⟩) k x
  rw [mass_out h]
  exact peak_nn x

lemma peak_greatest (x : ℕ) : IsGreatest (Set.range fun n => mass n x) (peak x) :=
  ⟨⟨arrival x,rfl⟩,by rintro _ ⟨n,rfl⟩; exact mass_peak n x⟩

lemma occurs_pos (h : occurs x) : 0 < x := by
  have ho := (mem_labels.mp (arrival_mem h)).1.1
  omega

lemma peak_inv (x : ℕ) : peak x ≤ (x:ℝ)⁻¹ := by
  by_cases h : occurs x
  · have hx : 0 < (x:ℝ) := by exact_mod_cast occurs_pos h
    rw [← one_div]
    exact (peak_le x).trans (one_div_le_one_div_of_le hx (by linarith))
  exact (not_lt.mp (mt peak_pos.mp h)).trans (by positivity)

lemma large_entry (hn : 1 < n) (hx : x ∈ fresh (n-1)) : 2^n ≤ x := by
  have ha := (Finset.mem_sdiff.mp hx).1
  have hb := (Finset.mem_sdiff.mp hx).2
  have hw := ((mem_labels.mp ha).1).prefix (by omega : 0 < n-1)
  have ht : 2^(dur (n-1) x+1) ≤ x :=
    not_lt.mp fun e => hb (displayed_iff.mpr ⟨hw,e⟩)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by
    have := dur_ge hw.1 (n-1)
    omega : n ≤ dur (n-1) x+1)).trans ht

lemma small_entry (hx : x ∈ labels n) : x < 2^(3*n) := by
  obtain ⟨hw,hl⟩ := displayed_iff.mp hx
  cases n with
  | zero => have := hw.depth; omega
  | succ n =>
    exact lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (Histories.duration_bound hw).2.2)

lemma lower_clock (hx : x ∈ fresh (n-1)) (hm : 2*m < n) (hm' : 0 < m) :
    3^m < x := by
  have hv : 3^m ≤ 2^(2*m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) m
  exact (hv.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hm)).trans_le
    (large_entry (by omega) hx)

lemma upper_clock (hx : x ∈ labels n) (hm : 3^m < x) : m < 2*n := by
  by_contra! h
  have hh : 2^(3*n) ≤ 3^(2*n) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) n
  exact (small_entry hx).not_ge ((hh.trans (Nat.pow_le_pow_right (by decide) h)).trans hm.le)

end
end Collatz.Weights
