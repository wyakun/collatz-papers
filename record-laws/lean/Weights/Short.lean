module

public import Weights.PairedCuts
public import Weights.Bounds

/-! A smaller witness of the very same pair of finite comparisons.
Only sites above the first cutoff need storage, in units of 35.
No existence hypothesis about this more restrictive format is needed
in the proof of the article's main results. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

open Finset Function B2
open scoped Classical

noncomputable section

variable {n y k i r a : ℕ}

abbrev ShortTable :=
  ∀ i : Fin 1152, ∀ u : Fin nUnits, active (i.val+1) (residue u) 0 → Fin (2^22)

def expand (w : ShortTable) : Table := fun i u =>
  if h : active (i.val+1) (residue u) 0 then
    ⟨35*(w i u h).val,by
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (w i u h).isLt (by decide : 0 < 35))
      decide⟩
  else ⟨35,by decide⟩

def shorten (v : Table) : ShortTable := fun i u _ =>
  ⟨(v i u).val/35%(2^22),Nat.mod_lt _ (by decide)⟩

lemma read_at (v : Table) (hi : i < 1152) (hr : unit r) :
    readV v (i+1) r = (v ⟨i,hi⟩ ⟨slot r,slot_lt hr⟩).val := by
  unfold readV
  simp only [Nat.add_sub_cancel,← show slot r = r-1-r/3 from rfl,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (slot_lt hr)]

lemma expand_off (w : ShortTable) (hi : i < 1152) (hr : unit r)
    (h : ¬active (i+1) r 0) : readV (expand w) (i+1) r = 35 := by
  rw [read_at _ hi hr,expand]
  simp only [residue_slot hr,dite_eq_right h]

structure ShortCheck (w : ShortTable) : Prop where
  gap : ∀ j < 1152, ∀ r, unit r → active (j+1) r 0 →
    outlay (expand w) (j+1) r < den * readV (expand w) (j+1) r
  cap : ∀ j < 128, ∀ r, unit r → bandSum (expand w) (1025+j) r ≤ allowable (1025+j)

theorem short_iff (w : ShortTable) : ShortCheck w ↔ Checked (expand w) := by
  constructor
  · intro hw
    constructor
    · intro j hj r hr hu
      have h := mem_range.mp hj
      have hr' : unit r := ⟨mem_range.mp hr,hu⟩
      by_cases ha : active (j+1) r 0
      · exact hw.gap j h r hr' ha
      rw [outlay_zero _ ha,expand_off _ h hr' ha]
      decide
    intro j hj r hr hu
    have h := (allowable_iff (by omega : 1024 < 1025+j) _).mp
      (hw.cap j (mem_range.mp hj) r ⟨mem_range.mp hr,hu⟩)
    rwa [show 1025+j-1=1024+j by omega] at h
  intro hw
  constructor
  · intro j hj r hr _
    exact hw.gap j (mem_range.mpr hj) r (mem_range.mpr hr.1) hr.2
  intro j hj r hr
  rw [allowable_iff (by omega),show 1025+j-1=1024+j by omega]
  exact hw.cap j (mem_range.mpr hj) r (mem_range.mpr hr.1) hr.2

lemma shorten_le (v : Table) (h : ∀ i u, 35 ≤ (v i u).val) :
    expand (shorten v) ≤ v := by
  intro i u
  rw [expand]
  split
  · change 35*(((v i u).val/35)%(2^22)) ≤ (v i u).val
    exact (Nat.mul_le_mul_left _ (Nat.mod_le _ _)).trans (Nat.mul_div_le _ _)
  exact h i u

lemma boundAt_mono {v w : Table} (h : w ≤ v) (i r k : ℕ) :
    boundAt w i r k ≤ boundAt v i r k := by
  unfold boundAt
  dsimp only
  split
  · apply max_le_max le_rfl
    apply Finset.sup_le
    intro j hj
    apply le_trans _ (le_sup hj)
    split
    · exact h _ _
    exact le_rfl
  exact le_rfl

lemma outlay_mono {v w : Table} (h : w ≤ v) (i r : ℕ) :
    outlay w i r ≤ outlay v i r :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (boundAt_mono h _ _ _)

lemma bandSum_mono {v w : Table} (h : w ≤ v) (i r : ℕ) :
    bandSum w i r ≤ bandSum v i r :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (h _ _)

lemma shorten_active (v : Table) (hh : ∀ i u, (v i u).val < 35*2^22)
    (hi : i < 1152) (hr : unit r) (ha : active (i+1) r 0) :
    readV (expand (shorten v)) (i+1) r = 35*(readV v (i+1) r/35) := by
  have hl : (v ⟨i,hi⟩ ⟨slot r,slot_lt hr⟩).val/35 < 2^22 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 35),mul_comm (2^22)]
    exact hh _ _
  rw [read_at _ hi hr,read_at _ hi hr,expand]
  simp only [residue_slot hr,dite_eq_left ha,shorten,Nat.mod_eq_of_lt hl]

theorem shorten_valid {v : Table} (hv : Checked v)
    (hl : ∀ i u, 35 ≤ (v i u).val)
    (hh : ∀ i u, (v i u).val < 35*2^22)
    (hs : ∀ j < 1152, ∀ r, unit r → active (j+1) r 0 →
      outlay v (j+1) r + 35*den ≤ den*readV v (j+1) r) :
    ShortCheck (shorten v) := by
  have he := shorten_le v hl
  constructor
  · intro j hj r hr ha
    apply lt_of_le_of_lt (outlay_mono he _ _)
    rw [shorten_active _ hh hj hr ha]
    have h := hs j hj r hr ha
    change outlay v (j+1) r + 35*1000000000 ≤ 1000000000*readV v (j+1) r at h
    change _ < 1000000000*(35*(readV v (j+1) r/35))
    omega
  intro j hj r hr
  apply (bandSum_mono he _ _).trans
  rw [allowable_iff (by omega),show 1025+j-1=1024+j by omega]
  exact hv.cap j (mem_range.mpr hj) r (mem_range.mpr hr.1) hr.2

end
end Grid
end Collatz.Weights
