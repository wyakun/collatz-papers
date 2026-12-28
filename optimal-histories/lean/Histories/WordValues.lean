module

public import Histories.Periods

/-! The finite-sum formula of Section 2 and invariance of the record condition under translation of a word. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

/-- The table consists of exactly one full period, including the depth-zero
initialization with the single row y = 1 when n = 0. -/
theorem rows_card (n : ℕ) : (rows n).card = 3^n := by
  rw [← card_range (3^n)]
  symm
  apply card_bij (fun a _ => 2*a+1)
  · intro a ha
    rw [mem_range] at ha
    rw [mem_rows]
    omega
  · intro a _ b _ h
    omega
  intro y hy
  rw [mem_rows] at hy
  exact ⟨y/2,mem_range.mpr (by omega),by omega⟩

variable {w : List ℕ}

/-- Partial sums of the letters are sums of list prefixes. -/
theorem offset_sum (w : List ℕ) :
    offset w = ∑ j ∈ range w.length, 3^(w.length-1-j)*2^(w.take j).sum := by
  induction w with
  | nil => simp [offset]
  | cons a w ih =>
    rw [offset,ih,List.length_cons,sum_range_succ',mul_sum,add_comm]
    simp only [List.take_succ_cons,List.take_zero,List.sum_nil,List.sum_cons,
      Nat.add_sub_cancel,Nat.sub_zero,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show w.length-(j+1)=w.length-1-j by omega,pow_add]
    ring

theorem bias_word (h : Realizes w x) :
    bias w.length x = offset w / (2:ℝ)^w.sum := by
  have he : (2:ℝ)^w.sum * U^[w.length] x = 3^w.length*x + offset w := by
    exact_mod_cast coded h
  rw [bias,gain,dur,h.2]
  field_simp
  linarith only [he]

lemma word_endpoint (hx : Realizes w x) (hz : Realizes w z) :
    U^[w.length] x ≡ U^[w.length] z [MOD 3^w.length] := by
  apply Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left w.length).pow_right w.sum)
  rw [coded hx,coded hz]
  simp [Nat.ModEq,Nat.add_mod]

theorem word_record (hx : Realizes w x) (hz : Realizes w z) :
    Win w.length x ↔ Win w.length z := by
  have hu := word_endpoint hx hz
  have hv := hu.of_dvd (pow_dvd_pow 3 (Nat.sub_le w.length 1))
  simp only [Win,hx.1,hz.1,bias_word hx,bias_word hz,table_period hu,table_period hv]

end
end Collatz.Histories
