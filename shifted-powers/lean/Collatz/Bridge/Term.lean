module

public import Collatz.Bridge.Renewal
public import Collatz.Bridge.Fold
public import Collatz.Bridge.Ladder

/-!
# Summands in the ladder recurrence

At the far end of the sum the unrestricted part can be short.
An extra factor 1/(n-j+1) keeps the bound small for fixed j.
-/

@[expose] public section

namespace Collatz.Bridge

open Rates Finset Classical Filter
open scoped Topology

noncomputable section

def localCost (q A : ℝ) := 2*stripCost q A * (1/varBit q)

lemma localCost_pos {q A : ℝ} (hq : Bias q) (ha : 0 ≤ A) : 0 < localCost q A :=
  mul_pos (mul_pos (by norm_num) (strip_pos hq ha)) (one_div_pos.mpr (varBit_pos hq))

namespace Line

variable {D : Line} {A x : ℝ} {n j : ℕ}

def term (D : Line) (j m : ℕ) (x : ℝ) :=
  ∑ u ∈ D.strip j x, D.Q D.q j u * D.atom D.q m (x-u)

lemma term_nonneg (hD : D.Regular) (j m : ℕ) (x : ℝ) : 0 ≤ D.term j m x :=
  sum_nonneg fun _ _ => mul_nonneg (Q_nonneg hD _ _) (atom_nonneg hD _ _)

lemma term_bound (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (j m : ℕ) :
    D.term j m x * rt m ≤ stripCost D.q A * decay j * (1/varBit D.q) := by
  have hv := varBit_pos hD.1
  apply le_trans _ (mul_le_mul_of_nonneg_right (part_le hD ha hx j)
    (one_div_pos.mpr hv).le)
  rw [term,part,sum_mul,sum_mul]
  apply sum_le_sum
  intro u _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (atom_upper hD _ _) (Q_nonneg hD _ _)

lemma term_zero (D : Line) (j : ℕ) (x : ℝ) : D.term j 0 x = 0 := by
  apply sum_eq_zero
  intro u hu
  have h : u < x := (mem_strip.mp hu).2.2
  have hz : D.atom D.q 0 (x-u) = 0 := by
    rw [Line.atom,law]
    apply sum_eq_zero
    intro w hw
    simp only [mem_filter,mem_bag,List.length_eq_zero_iff] at hw
    have he := hw.2
    rw [hw.1,rise_nil] at he
    linarith
  rw [hz,mul_zero]

lemma recurrence (D : Line) (n : ℕ) (x : ℝ) :
    n * D.Q D.q n x = ∑ j ∈ range (n+1), D.term j (n-j) x := by
  rw [sum_range_succ,Nat.sub_self,term_zero,add_zero]
  exact D.ladder _ _ _

lemma near_term (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (h : 2*j ≤ n) :
    rt n * D.term j (n-j) x ≤ localCost D.q A * decay j := by
  apply le_trans (mul_le_mul_of_nonneg_right (rt_compare h) (term_nonneg hD _ _ _))
  have hb := term_bound hD ha hx j (n-j)
  unfold localCost
  linarith

lemma far_term (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (h : 2*j ≤ n) :
    rt n * D.term (n-j) j x ≤ (localCost D.q A / rt j) / ((↑(n-j):ℝ)+1) := by
  have h₁ := rt_pos (n-j)
  have h₂ := rt_pos j
  apply le_trans (mul_le_mul_of_nonneg_right (rt_compare h) (term_nonneg hD _ _ _))
  rw [← rt_sq, div_div, le_div_iff₀ (by positivity)]
  have hb := term_bound hD ha hx (n-j) j
  rw [decay, ← div_eq_mul_one_div (stripCost D.q A),div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hb
  unfold localCost
  linarith

lemma far_majorant (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (h : 2*j ≤ n) :
    rt n * D.term (n-j) j x ≤ localCost D.q A * decay j := by
  have hc := localCost_pos hD.1 ha
  have h₁ := rt_pos j
  apply (far_term hD ha hx h).trans
  rw [decay,← div_eq_mul_one_div,div_div,pow_succ,rt_sq,mul_comm ((j:ℝ)+1)]
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr (show j ≤ n-j by omega)) le_rfl) h₁.le

end Line

end

end Collatz.Bridge
