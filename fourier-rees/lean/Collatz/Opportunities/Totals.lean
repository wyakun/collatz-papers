module

public import Collatz.Opportunities.Counting

/-!
# A marked pair accounts for at most thirty windows
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Matching Rees Precision Fourier Classical

variable {m t s a b : ℕ}

def charged (a b : ℕ) (w z : Bits m) :=
  (selected (starts m) (mask z)).filter (marked (m+1) a b (place w))

def available (A : Finset ℕ) (m t k : ℕ) :=
  m-(t+k+1) ∈ A ∧ t+k+1 < m

lemma charge_window (w z : Bits m) (hs : count w+1 = s)
    (a b : ℕ) (ht : t ∈ range (m-29)) :
    look (mark a b) s t w z ≤
      ∑ k ∈ range 30, flag (available (charged a b w z) m t k) := by
  have hu := mem_range.mp ht
  have hn (k : ℕ) (_ : k ∈ range 30) :
      0 ≤ flag (available (charged a b w z) m t k) := flag_nn _
  unfold look mark
  by_cases h : hasMark a b (s-ones w t) (t+1) (crop 30 w t) (crop 30 z t)
  · rw [yes h]
    obtain ⟨k,hk,hc⟩ := h
    have hh := shift_hit w z s (by omega : t+30 ≤ m) hk hc
    have he : available (charged a b w z) m t k :=
      ⟨mem_filter.mpr (match_mark w z hs (by omega : 0 < m-(t+k+1)) (by omega) hh),
        by omega⟩
    exact (yes he).ge.trans (single_le_sum hn (mem_range.mpr (by omega : k < 30)))
  rw [no h]
  exact sum_nonneg hn

lemma one_offset (A : Finset ℕ) (m k : ℕ) :
    (∑ t ∈ range (m-29), flag (available A m t k)) ≤ A.card := by
  have hh := card_le_card_of_injOn (s := (range (m-29)).filter fun t => available A m t k)
    (t := A) (fun t => m-(t+k+1)) (fun t ht => (mem_filter.mp ht).2.1)
    (by
      intro t ht v hv he
      have := (mem_filter.mp ht).2.2
      have := (mem_filter.mp hv).2.2
      dsimp at he
      omega)
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hh

/-- For each offset the map from a window to the pair is injective. -/
theorem mark_comparison (w z : Bits m) (hs : count w+1 = s) (a b : ℕ) :
    windowsWon a b s w z ≤ 30 * hits (selected (starts m) (mask z))
      (marked (m+1) a b (place w)) := by
  apply (sum_le_sum (fun _ ht => charge_window w z hs a b ht)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun k _ => one_offset (charged a b w z) m k)).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  rfl

end

end Collatz.Opportunities
