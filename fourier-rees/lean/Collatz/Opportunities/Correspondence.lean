module

public import Collatz.Opportunities.Encoding

/-!
# Rank and length of a mixed pair in the two orders
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Matching Rees Precision Fourier Classical

variable {m t j s k a b : ℕ}

lemma mixed_match (w : Bits m) (hj : 0 < j) (he : j+t+1 = m) :
    Mixed (place w) j ↔ mixed w t := by
  have hl : j ∈ place w ↔ letter w (t+1) = true := by
    rw [← place_bit w (by omega : t+1 < m),show m-(t+1) = j by omega]
  have hr : j+1 ∈ place w ↔ letter w t = true := by
    rw [← place_bit w (by omega : t < m),show m-t = j+1 by omega]
  simp only [Mixed,Forward,Backward,hl,hr,mixed]
  cases letter w t <;> cases letter w (t+1) <;> decide

lemma rank_pair (w : Bits m) (hs : count w+1 = s) (he : j+t+1 = m)
    (hm : Mixed (place w) j) :
    rank (place w) j + 1 = s-ones w t := by
  have hh := rank_prefix w (by omega : t ≤ m)
  rw [show m+1-t = j+2 by omega,rank_step,rank_step] at hh
  rcases hm with hm|hm
  · rw [ite_eq_left hm.1,ite_eq_right hm.2] at hh
    omega
  rw [ite_eq_right hm.1,ite_eq_left hm.2] at hh
  omega

def whiteAt (m : ℕ) (W : Word) (j : ℕ) := success (right (m+1) 0 0 1) δ W j

lemma match_white (w : Bits m) (hs : count w+1 = s) (hj : 0 < j)
    (he : j+t+1 = m) (hw : whiteAt m (place w) j) (hi : 29 ≤ rank (place w) j + 1) :
    prize (s-ones w t) (t+1) (crop 30 w t) = 1 := by
  have hx := hw.2 0
  rw [right,Int.cast_zero,sub_zero,Int.cast_one,one_mul,Nat.add_zero,Nat.add_zero,
    show m+1-(j+1) = t+1 by omega,abs_div,abs_of_pos (M_real _)] at hx
  apply yes
  constructor
  · rw [← rank_pair w hs he hw.1,x,ite_eq_left hi]
    exact hx
  rw [mixed,crop_letter _ _ (by decide : 0 < 30),crop_letter _ _ (by decide : 0+1 < 30),
    Nat.add_zero]
  exact (mixed_match w hj he).mp hw.1

def starts (m : ℕ) := (range m).erase 0

lemma starts_free (m : ℕ) : ∀ j ∈ starts m, Free (m+1) j := by
  intro j hj
  obtain ⟨hne,hh⟩ := mem_erase.mp hj
  have := mem_range.mp hh
  exact ⟨by omega,by omega⟩

def selectedHit (a b : ℕ) (w z : Bits m) (j : ℕ) :=
  j ∈ selected (starts m) (mask z) ∧ marked (m+1) a b (place w) j

lemma match_mark (w z : Bits m) (hs : count w+1 = s) (hj : 0 < j) (he : j+t+1 = m)
    (hh : successAt a b s 1 w z t) : selectedHit a b w z j := by
  have hm := (mixed_match w hj he).mpr hh.1
  refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,?_⟩,hm,?_⟩
  · rw [mask,mask,show m-(j+1) = t by omega,show m-j = t+1 by omega]
    exact ⟨hh.2.1,hh.2.2.1⟩
  rw [detects,rank_pair w hs he hm,show m+1-(j+1) = 1+t by omega]
  exact hh.2.2.2

lemma shift_hit (w z : Bits m) (s : ℕ) (ht : t+30 ≤ m) (hk : k < 29)
    (hh : successAt a b (s-ones w t) (t+1) (crop 30 w t) (crop 30 z t) k) :
    successAt a b s 1 w z (t+k) := by
  simp only [successAt,mixed,crop_letter _ _ (show k < 30 by omega),
    crop_letter _ _ (show k+1 < 30 by omega),Nat.sub_sub,← crop_ones w ht (by omega : k ≤ 30),
    show t+1+k = 1+(t+k) by omega] at hh
  exact hh

end

end Collatz.Opportunities
