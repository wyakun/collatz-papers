module

public import Collatz.SquareProfile.Independence
public import Collatz.Powers.SecondEvents

/-!
# Finite law after a viable prescribed prefix
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {n m t L h : ℕ}

def start (n m : ℕ) : ℝ := m - (n:ℝ)*slope

def holds (c : Condition) (n m : ℕ) (w : Bits L) : Prop :=
  match c with
  | high => True
  | safe => ∀ i, i ≤ L → 0 < start n m + height slope 1 w i

def keep (c : Condition) (n m t : ℕ) (w : Bits L) : Prop :=
  bar t ≤ m + count w ∧ holds c n m w

def cell (c : Condition) (n m t h : ℕ) (w : Bits L) : Prop :=
  m + count w = bar t + h ∧ holds c n m w

def fair (P : Bits L → Prop) := ∑ w : Bits L, if P w then (1:ℝ)/2^L else 0

def chance (c : Condition) (n m t : ℕ) :=
  fair (L := t-n) (keep c n m t)

lemma safe_join (hu : 0 < n) (u : Bits n) (v : Bits L) (hs : Safe u) :
    Safe (Fin.append u v) ↔ holds safe n (count u) v := by
  rw [safe_iff,holds]
  rw [safe_iff] at hs
  have h (i) (hi : i ≤ L) :
      ((n+i:ℕ):ℝ)*slope < ones (Fin.append u v) (n+i) ↔
        0 < start n (count u) + height slope 1 v i := by
    rw [ones_append_right _ _ hi,start,height,count]
    push_cast
    constructor <;> intro hh <;> linarith
  constructor
  · exact fun ha i hi => (h i hi).mp (ha _ (by omega) (by omega))
  intro ha j hj hjt
  by_cases hj' : j ≤ n
  · rw [ones_append_left u v hj']
    exact hs _ hj hj'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ j)
  exact (h i (by omega)).mpr (ha i (by omega))

theorem viable (hu : 0 < n) (u : Bits n) (v : Bits L) (hs : Safe u) (c : Condition) :
    event c (Fin.append u v) ↔ keep c n (count u) (n+L) v := by
  have hi : High (Fin.append u v) ↔ bar (n+L) ≤ count u + count v := by
    rw [high_iff,count_append]
  cases c with
  | high => simpa only [event,keep,holds,and_true] using hi
  | safe =>
    rw [event,keep,← safe_join hu u v hs]
    exact ⟨fun h => ⟨hi.mp (Safe.high h (by omega)),h⟩,And.right⟩

lemma allocate (c : Condition) (hm : m ≤ n) (hf : n+L = t) (w : Bits L) :
    (if keep c n m t w then (1:ℝ)/2^L else 0) =
      ∑ h ∈ range (t+1), if cell c n m t h w then (1:ℝ)/2^L else 0 := by
  by_cases hp : keep c n m t w
  · let j := m+count w-bar t
    have he : m+count w = bar t+j := Nat.add_sub_of_le hp.1 |>.symm
    have hj : j ∈ range (t+1) := mem_range.mpr (by unfold j; have := count_le w; omega)
    rw [ite_eq_left hp,sum_eq_single_of_mem j hj,
      ite_eq_left (show cell c n m t j w from ⟨he,hp.2⟩)]
    intro i _ hne
    exact ite_eq_right (fun h => hne (by have hh := h.1; omega))
  rw [ite_eq_right hp]
  exact (sum_eq_zero fun h _ => ite_eq_right
    (fun hv : cell c n m t h w => hp ⟨by have := hv.1; omega,hv.2⟩)).symm

theorem fair_total (c : Condition) (hm : m ≤ n) (ht : n ≤ t) :
    chance c n m t = ∑' h, fair (L := t-n) (cell c n m t h) := by
  rw [chance,fair,tsum_eq_sum (s := range (t+1))]
  · simp only [allocate c hm (Nat.add_sub_of_le ht),fair]
    rw [sum_comm]
  intro h hh
  rw [mem_range] at hh
  apply sum_eq_zero
  intro w _
  exact ite_eq_right (fun hv : cell c n m t h w => by
    have := hv.1
    have := count_le w
    omega)

end

end Collatz.FixedPrefix
