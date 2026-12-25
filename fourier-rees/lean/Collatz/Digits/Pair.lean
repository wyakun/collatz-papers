module

public import Collatz.Digits.Shift

/-!
# Every translated pair hits the good set
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {e i u : ℕ}

lemma lower_queries (he : e ≤ 1) (hi : 2 ≤ i) (hu : Odd u)
    (b j : ℕ) {s : ℕ} (hs : s < i) :
    ∃ z : ℕ, query (2^e*u) b s (j+offset e i) = query (2^e*u) b s j + z := by
  obtain ⟨z,_,hz⟩ := flip he hi hu (j+b)
  obtain ⟨v,hv⟩ := pow_dvd_pow (4:ℕ) hs
  refine ⟨2*v*z,?_⟩
  unfold query
  rw [show j+offset e i+b=j+b+offset e i by omega,hz,hv]
  push_cast
  field_simp

lemma upper_query (he : e ≤ 1) (hi : 2 ≤ i) (hu : Odd u) (b j : ℕ) :
    ∃ z : ℕ, query (2^e*u) b i (j+offset e i) =
      query (2^e*u) b i j + 1/2 + z := by
  obtain ⟨z,h,hz⟩ := flip he hi hu (j+b)
  obtain ⟨z',rfl⟩ := h.exists_bit1
  refine ⟨z',?_⟩
  unfold query
  rw [show j+offset e i+b=j+b+offset e i by omega,hz,pow_succ (4:ℕ)]
  push_cast
  field_simp
  ring

def success (δ x : ℝ) := 2*δ < |x-round x|

lemma translated (δ x : ℝ) (z : ℕ) : success δ (x+z) ↔ success δ x := by
  unfold success
  rw [round_add_natCast,Int.cast_add,Int.cast_natCast,add_sub_add_right_eq_sub]

lemma either_side {δ : ℝ} (hd : δ < 1/8) (x : ℝ) :
    success δ x ∨ success δ (x+1/2) := by
  unfold success
  by_contra! h
  obtain ⟨ha,hb⟩ := abs_le.mp h.1
  obtain ⟨hc,hd'⟩ := abs_le.mp h.2
  have hh : (round x:ℤ) < round (x+1/2) := by
    apply (Int.cast_lt (R := ℝ)).mp
    linarith
  have hx : (round x:ℝ)+1 ≤ round (x+1/2) := by exact_mod_cast (Int.add_one_le_iff.mpr hh)
  linarith

end

end Collatz.Digits
