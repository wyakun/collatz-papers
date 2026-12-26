module

public import Records.GapLaw
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The ballot estimate in natural logarithms. It applies to any subevent and allows a closed interval of length one. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

variable {n S X i : ℕ} {w : Bits S} {a b D : ℝ} {F : Schedule}

variable {x y : ℝ} {d : ℕ}

open Collatz.Bridge (decay_pos)

def within (x y : ℝ) (w : Bits S) : Prop :=
  (∀ j ≤ S, 0 ≤ x+walk w j) ∧ y ≤ x+walk w S ∧ x+walk w S ≤ y+1

def gapWindow (n : ℕ) (x y : ℝ) (F : Schedule) : Prop :=
  (∀ i ≤ n, 0 ≤ x+((i:ℝ)*log 3-F.E i*log 2)) ∧
    y ≤ x+((n:ℝ)*log 3-F.E n*log 2) ∧ x+((n:ℝ)*log 3-F.E n*log 2) ≤ y+1

lemma walk_at (hf : F.Follows n X) (hz : F.E 0=0) (he : F.E n=S) (hi : i ≤ n) :
    walk (bits X S) (F.E i) = (i:ℝ)*log 3 - F.E i*log 2 := by
  rw [walk,ones_bits X ((F.inc.monotone hi).trans_eq he),(times hf hz hi).1]

lemma project (hf : F.Follows n X) (hz : F.E 0=0) (he : F.E n=S)
    (h : gapWindow n x y F) : within x y (bits X S) := by
  have he' := walk_at hf hz he (le_refl n)
  rw [he] at he'
  subst S
  refine ⟨fun j hj => ?_,by rw [he']; exact h.2⟩
  induction hj using Nat.decreasingInduction with
  | self => rw [he']; exact h.1 _ le_rfl
  | of_succ j hj ih =>
    by_cases ho : T^[j] X%2 = 1
    · obtain ⟨i,hi,rfl⟩ := (hf.at_time hj).mp ho
      rw [walk_at hf hz rfl hi.le]
      exact h.1 _ hi.le
    have ht : T^[j] X%2 = 0 := by omega
    rw [walk,ones_bits X hj,oddCount,ht,Nat.add_zero,Nat.cast_add,Nat.cast_one] at ih
    rw [walk,ones_bits X hj.le]
    linarith only [ih,Real.log_two_gt_d9]

lemma window_transfer (h : selected n (gapWindow n x y) w) : within x y w := by
  obtain ⟨X,rfl⟩ := realize w
  obtain ⟨hw,h⟩ := h
  exact project ((dates_iff hw).mpr (marks_bits _ _).symm) (first hw) (terminal hw) h

theorem bit_ballot (hx : 0 ≤ x) (hy : 0 ≤ y) (S : ℕ) :
    prob slope (within x y (S := S)) ≤
      constantB*(x+1)*(y+2)*Collatz.Bridge.decay S := by
  have ht : 1 < log 3 := by linarith [Real.log_three_gt_d9]
  have hp := zero_lt_one.trans ht
  have hu : 0 ≤ x/log 3 := div_nonneg hx hp.le
  have hv : 0 ≤ y/log 3 := div_nonneg hy hp.le
  refine le_trans (unit_cost hu hv _ ?_) ?_
  · intro w h
    have hh j : (x/log 3+level w j)*log 3 = x+walk w j := by
      rw [walk_eq,add_mul,div_mul_cancel₀ _ hp.ne']; rfl
    refine ⟨fun j hj => (nonneg_of_mul_nonneg_left ?_ hp),?_,?_⟩
    · exact (hh j).symm ▸ h.1 _ hj
    · rw [div_le_iff₀ hp,hh]; exact h.2.1
    apply (mul_lt_mul_iff_left₀ hp).mp
    rw [hh,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [ht,h.2.2]
  have hc := constantB_pos
  have hd := decay_pos S
  gcongr
  · exact div_le_self hx ht.le
  exact div_le_self hy ht.le

end Gaps

end
end Collatz.B2
