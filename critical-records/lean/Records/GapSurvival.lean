module

public import Records.GapSample

/-! The endpoint inequalities on a schedule force survival at all bit times. The last endpoint need not itself be odd in the chosen binary lift. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

variable {n S X i : ℕ} {w : Bits S} {a b D : ℝ} {F : Schedule}

def heightAt (F : Schedule) (i : ℕ) : ℝ := (F.B i:ℝ)/2^F.E i

def gapWeak (n : ℕ) (a b : ℝ) (F : Schedule) :=
  (∀ i, 0 < i → i ≤ n → a ≤ heightAt F i) ∧
    ∃ i ≤ n, (i:ℝ)*log 3 - F.E i*log 2 ≤ -b

def recordAt (n : ℕ) (F : Schedule) :=
  ∃ X, F.Follows n X ∧ actual n 0 (bits X (F.E n))

lemma times (hf : F.Follows n X) (hz : F.E 0 = 0) (hi : i ≤ n) :
    oddCount X (F.E i) = i ∧ offset X (F.E i) = F.B i := by
  have hc : oddCount X (F.E i) = i := by
    induction i with
    | zero => rw [hz]; rfl
    | succ i ih =>
      rw [F.next,oddCount_add,ih (by omega),
        (single_gap (hf.at_one hi) (F.gap_pos i) (hf.gap_value hi)).2]
  have he := Collatz.affine X (F.E i)
  rw [hc] at he
  exact ⟨hc,Nat.add_left_cancel (he.symm.trans (hf.affine hi))⟩

lemma live_gap (hf : F.Follows n X) (hz : F.E 0=0) (he : F.E n=S)
    (hw : gapWeak n a b F) :
    live a 0 (bits X S) ∧ ∃ j ≤ S, walk (bits X S) j ≤ -b := by
  have nonempty (i : ℕ) (hi : 0 < F.E i) : 0 < i :=
    F.inc.lt_iff_lt.mp (by rwa [hz])
  constructor
  · intro j hj hj'
    rw [flow_bits X hj']
    induction hj' using Nat.decreasingInduction with
    | self =>
      subst S
      rw [(times hf hz le_rfl).2]
      exact hw.1 n (nonempty n hj) le_rfl
    | of_succ j h ih =>
      by_cases ho : T^[j] X % 2 = 1
      · obtain ⟨i,hi,rfl⟩ := (hf.at_time (h.trans_eq he.symm)).mp ho
        rw [(times hf hz hi.le).2]
        exact hw.1 i (nonempty i hj) hi.le
      have ho' : T^[j] X % 2 = 0 := by omega
      have ht := ih (by omega)
      simp [offset,ho',pow_succ] at ht
      apply ht.trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have : 0 < (2:ℝ)^j := by positivity
        linarith)
  obtain ⟨i,hi,hb⟩ := hw.2
  have hj := (F.inc.monotone hi).trans_eq he
  exact ⟨_,hj,by rw [walk,ones_bits X hj,(times hf hz hi).1]; exact hb⟩

lemma selected_record (h : selected n (recordAt n) w) : actual n 0 w := by
  obtain ⟨hw,X,hf,ha⟩ := h
  rw [terminal hw,dates_bits.mp ((dates_iff hw).mp hf)] at ha
  exact ha

lemma read_live (h : selected n (gapWeak n a b) w) :
    live a 0 w ∧ ∃ j ≤ S, walk w j ≤ -b := by
  obtain ⟨X,rfl⟩ := realize w
  obtain ⟨hw,hweak⟩ := h
  exact live_gap ((dates_iff hw).mpr (marks_bits _ _).symm) (first hw)
    (terminal hw) hweak

end Gaps

end
end Collatz.B2
