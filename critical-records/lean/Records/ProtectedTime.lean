module

public import Records.Cancel
public import Records.ActualClock

/-! Section 8. Exclude meetings all the way through the actual duration of the protected record. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {X Z a d k n m S p J D e : ℕ} {t B U ε : ℝ} {x : Bits S}

/-- The first m gaps can occupy strictly more than m bits.
An equality even during a string of zeros propagates to their odd endpoint. -/
theorem protected_time (hs : screen n p m J t B U ε x)
    (hw : witness n m t ε x X Z k D) (hm : 0 < m)
    (ha : a ≤ Starts.time m X) (hS : a+d=S) (hD : e+d=D) : T^[a] X ≠ T^[e] Z := by
  intro h
  obtain ⟨_,⟨i,hi,hr,ho⟩,_,hc,_⟩ := hs
  have hx := hw.1.1
  rw [← hx,front_bits hi] at hr
  have hu := hr.1
  rw [count_bits] at hu
  have he : T^[i] X%2=1 := by
    rcases ho with ht|ht
    · rw [ht]; exact hw.1.2.end_odd
    have hit : i < S := by
      by_contra! hf
      simp [input,not_lt.mpr hf] at ht
    rw [← hx,input,dite_eq_left hit] at ht
    by_contra hn
    simp [bits,hn] at ht
  have hai : a ≤ i := ha.trans (Starts.time_eq hw.1.2.start_odd hu he).le
  have heq : T^[i] X = T^[e+(i-a)] Z := by
    rw [iterate_split,← h,← iterate_split,Nat.add_sub_of_le hai]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hd : D=e+(i-a)+u := by omega
  rw [hd] at hw
  exact cancel_at hw hc hm hr he heq

end
end Collatz.B2
