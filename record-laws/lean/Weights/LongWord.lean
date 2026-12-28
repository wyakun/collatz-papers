module

public import Weights.Price431
public import Weights.Rigidity
public import Weights.Attain
public import Histories.WordValues

/-! Word data for a duration maximizer at every depth. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Squares.Distances

variable {w v : ℝ}

lemma alignedAt.next (h : alignedAt r n y) (hr : r < 3) (he : 2^2*k=3*y+1) :
    alignedAt (r+1) (n+1) k := by
  have hc : Nat.Coprime (3^(n+1)) 8 := (by decide : Nat.Coprime 3 8).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime hc
  unfold alignedAt at h
  rw [pow_succ']
  have hm := Nat.ModEq.mul_left' 3 h
  unfold Nat.ModEq at hm ⊢
  interval_cases r <;> norm_num [root,shiftBy] at hm ⊢
  · have ht : 3*(431*y) ≡ 3*119 [MOD 3*3^n] := by simpa [Nat.ModEq] using hm
    have hv := (ht.add_right 431).mul_left 2
    conv at hv => lhs; rw [show 2*(3*(431*y)+431)=8*(431*k) by omega]
    exact hv
  · have ht : 3*(431*y) ≡ 3*197 [MOD 3*3^n] := by simpa [Nat.ModEq] using hm
    have hv := (ht.add_right 431).mul_left 4
    conv at hv => lhs; rw [show 4*(3*(431*y)+431)=8*(431*(2*k)) by omega]
    exact hv
  · have ht : 3*(431*(2*y)) ≡ 3*511 [MOD 3*3^n] := by simpa [Nat.ModEq] using hm
    have hv := (ht.add_right 862).mul_left 8
    conv at hv => lhs; rw [show 8*(3*(431*(2*y))+862)=8*(431*(8*k)) by omega]
    exact hv

lemma extreme_bits (h : 431*x = 15 + 2^(9*q+2+i+1)*d) :
    itinerary (4*q+1) x = extreme q := by
  induction q generalizing i with
  | zero =>
    have hu := (blocks h).1
    change dur 1 x = 2 at hu
    change [exponent x] = [2]
    simpa [dur,itinerary] using hu
  | succ q ih =>
    rw [show 9*(q+1)+2+i=9*q+2+(9+i) by omega] at h
    obtain ⟨e₁,e₂,e₃,e₄,_,_⟩ := four_gaps (blocks h).2
    have hr : regular (4*q+1) x := ⟨e₁,e₂,e₃,e₄⟩
    rw [show 4*(q+1)+1=4*q+1+4 by omega,itinerary_append,regular_word hr,ih h,extreme]

def longWord (q r : ℕ) := extreme q ++ List.replicate r 2

lemma long_shape (q r : ℕ) : (longWord q r).length = 4*q+1+r ∧
    (longWord q r).sum = 9*q+2+2*r ∧ Positive (longWord q r) := by
  have he : (extreme q).length = 4*q+1 ∧ (extreme q).sum = 9*q+2 ∧ Positive (extreme q) := by
    induction q with
    | zero => simp [extreme,Positive]
    | succ q ih =>
      obtain ⟨hl,hs,hp⟩ := ih
      simp [extreme,hl,hs,Positive] at *
      grind
  refine ⟨by simp [longWord,he.1],by simp [longWord,he.2.1]; omega,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact he.2.2 a h
  rw [(List.mem_replicate.mp h).2]
  decide

structure Ready (r n x : ℕ) : Prop where
  align : alignedAt r n (U^[n] x)
  price : 431*bias n x + 15*Histories.gain n x = topValue r

lemma Ready.next (h : Ready r n x) (hr : r < 3) (he : lastGap n x = 2) :
    Ready (r+1) (n+1) x := by
  have ht : 4*topValue (r+1) = 3*topValue r+431 := by
    interval_cases r <;> norm_num [topValue,root,shiftBy]
  refine ⟨h.align.next hr (by simpa only [he] using last_eq n x),?_⟩
  rw [bias_succ,gain_succ,up,scale]
  unfold lastGap at he
  rw [he]
  linarith only [h.price,ht]

lemma Ready.transfer (h : Ready r n x) (hx : x%2 = 1) (hy : y%2 = 1)
    (he : itinerary n x = itinerary n y) : Ready r n y := by
  have hu : Realizes (itinerary n x) x := ⟨hx,by simp⟩
  have hv : Realizes (itinerary n x) y := ⟨hy,by simpa using he.symm⟩
  have hh := word_endpoint hv hu
  have hb := (bias_word hv).trans (bias_word hu).symm
  rw [itinerary_length] at hh hb
  refine ⟨((hh.mul_left _).mul_left _).trans h.align,?_⟩
  rw [hb,show Histories.gain n y = Histories.gain n x by rw [Histories.gain,Histories.gain,
    dur,dur,he]]
  exact h.price

lemma ready_first (hx : x%2=1) (he : itinerary (4*q+1) x = extreme q) :
    Ready 0 (4*q+1) x := by
  obtain ⟨y,d,h⟩ := align (9*q+2+0+1)
  have hv : Ready 0 (4*q+1) y := by
    constructor
    · simpa [alignedAt,root,shiftBy] using locate_block (q := q) (i := 0) h
    rw [block_gain (q := q) (i := 0) h]
    simpa [topValue,root,shiftBy] using block_bias (q := q) (i := 0) h
  exact hv.transfer (block_odd (q := q) (i := 0) h) hx
    ((extreme_bits (q := q) (i := 0) h).trans he.symm)

lemma ready_word (hx : x%2=1) (hr : r ≤ 3) (he : itinerary (4*q+1+r) x = longWord q r) :
    Ready r (4*q+1+r) x := by
  induction r with
  | zero => exact ready_first hx (by simpa [longWord] using he)
  | succ r ih =>
    have hl := (long_shape q r).1
    have hg : longWord q (r+1) = longWord q r ++ [2] := by
      simp only [longWord,List.replicate_succ',List.append_assoc]
    rw [← Nat.add_assoc,itinerary_append,hg] at he
    obtain ⟨ha,hb⟩ := List.append_inj he (by rw [itinerary_length,hl])
    apply (ih (by omega) ha).next (by omega)
    exact List.singleton_inj.mp hb

end
end Slow
end Collatz.Weights
