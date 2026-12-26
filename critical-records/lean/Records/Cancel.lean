module

public import Records.AtOdd

/-! Section 8. A coincidence anywhere up to the protected odd cut is impossible, including coincidences during an even run. The omitted head of the veto is restored before cancellation. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {X Y Z i c d k n m S p J D a e : ℕ} {t B U ε : ℝ} {x : Bits S}

lemma unique_odd_time (hi : T^[i] X%2=1) (hj : T^[c] X%2=1)
    (he : oddCount X i = oddCount X c) : i = c := by
  rcases lt_trichotomy i c with h|h|h
  · have ha := odd_mono X (show i+1 ≤ c from h)
    rw [oddCount,hi] at ha
    omega
  · exact h
  have ha := odd_mono X (show c+1 ≤ i from h)
  rw [oddCount,hj] at ha
  omega

lemma Path.same_input {g b f u : ℝ} (h : Path X Y n g b) (q : Path X Y n f u) : b=u := by
  obtain ⟨i,hi,hc,_,hb⟩ := h.encode
  obtain ⟨j,hj,hd,_,hu⟩ := q.encode
  rw [count_bits] at hc hd
  have ht : i=j := unique_odd_time (X := X) (by rw [hi]; exact h.end_odd)
    (by rw [hj]; exact h.end_odd) (hc.trans hd.symm)
  rw [hb,hu,ht]

lemma cancel_at {w : Bits (i+d)}
    (hw : witness n m t ε w X Z k (c+d)) (hc : count w = n)
    (hm : 0 < m) (ha : actual m t (bits X i)) (ho : T^[i] X%2=1)
    (he : T^[i] X = T^[c] Z) : False := by
  obtain ⟨⟨rfl,hX⟩,_,_,_,hk,f,b,hZ,_,_,_,_,Y,r,v,u,v',u',hY,hv,_,hkr,_,hYZ⟩ := hw
  obtain ⟨hm',win⟩ := lift_record rfl ho hX.start_odd hm ha
  have hp := odd_segment hZ.start_odd (show T^[c] Z%2=1 by rw [← he]; exact ho)
  rw [← he] at hp
  have hr := hYZ.append hp
  have hEnd := hX.end_odd
  rw [iterate_split] at hEnd
  have tail := odd_segment ho hEnd
  rw [← iterate_split] at tail
  have full := hr.append tail
  rw [count_bits,oddCount_add,hm'] at hc
  rw [oddCount_add,← he] at hk
  have hs : r-k+oddCount Z c+oddCount (T^[i] X) d = r := by omega
  rw [hs] at full
  have hu := full.same_input hY
  have hp' := no_early_meeting win hr tail
  change Veto n (rate X (i+d)) (biasTerm X (i+d)) t r u at hv
  rw [rate_split,bias_split,← hc,← hu] at hv
  exact hp' (by rw [hs]; exact hv)

theorem protected_cancel (hs : screen n p m J t B U ε x)
    (hw : witness n m t ε x X Z k D) (hm : 0 < m)
    (ha : a ≤ m) (hS : a+d=S) (hD : e+d=D) : T^[a] X ≠ T^[e] Z := by
  intro h
  obtain ⟨_,⟨i,hi,hr,ho⟩,_,hc,_⟩ := hs
  have hx := hw.1.1
  rw [← hx,front_bits hi] at hr
  have hu := hr.1
  rw [count_bits] at hu
  have hai : a ≤ i := by have := oddCount_le X i; omega
  have he : T^[i] X%2=1 := by
    rcases ho with ht|ht
    · rw [ht]; exact hw.1.2.end_odd
    have hit : i < S := by
      by_contra! hf
      simp [input,not_lt.mpr hf] at ht
    rw [← hx,input,dite_eq_left hit] at ht
    by_contra hn
    simp [bits,hn] at ht
  have heq : T^[i] X = T^[e+(i-a)] Z := by
    rw [iterate_split,← h,← iterate_split,Nat.add_sub_of_le hai]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hd : D=e+(i-a)+u := by omega
  rw [hd] at hw
  exact cancel_at hw hc hm hr he heq

end
end Collatz.B2
