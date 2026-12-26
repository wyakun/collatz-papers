module

public import Records.Coefficient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators

/-! Rational evaluation of the Bellman recursion and of the coefficient for a
specified finite set of durations. Enumerate only the two-adic representatives.
The input is the duration set itself, with no decision on real inequalities. -/

@[expose] public section

namespace Collatz.B2.Exact

open Finset Function Starts Energy Rees

def branch (H : ℕ → ℚ) (y a : ℕ) : ℚ :=
  if 0 < a ∧ 2^a*y%3=1 then (3*H ((2^a*y-1)/3)+1)/2^a else 0

def maximum : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n+1, y => (range (n+4)).sup' (nonempty_range_iff.mpr (by omega))
      (branch (maximum n) y)

lemma maximum_cast (n y : ℕ) : (maximum n y : ℝ) = table n y := by
  induction n generalizing y with
  | zero => simp [maximum,table]
  | succ n ih =>
    have h (a : ℕ) : (branch (maximum n) y a : ℝ) = entry (table n) y a := by
      by_cases ha : 0 < a ∧ 2^a*y%3=1
      · simp [branch,entry,legal,ha,prev,up,ih]
      simp [branch,entry,legal,ha]
    have he : (range (n+4)).Nonempty := nonempty_range_iff.mpr (by omega)
    obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup' he (branch (maximum n) y)
    obtain ⟨b,hb,eb⟩ := exists_mem_eq_sup' he (entry (table n) y)
    rw [maximum,table]
    apply le_antisymm
    · rw [ea,h]
      exact le_sup' (f := entry (table n) y) ha
    rw [eb,← h,Rat.cast_le]
    exact le_sup' (f := branch (maximum n) y) hb

def height (S X : ℕ) : ℚ := (offset X S : ℚ)/2^S

def accepts (n S X : ℕ) : Bool :=
  decide (X%2=1 ∧ oddCount X S=n ∧ T^[S] X%2=1 ∧
    height S X = maximum n (T^[S] X) ∧ maximum (n-1) (T^[S] X) < height S X)

def value (n S X : ℕ) : ℚ :=
  if accepts n S X then (height S X-maximum (n-1) (T^[S] X))/(3^n/2^S) else 0

def row (n S : ℕ) : ℚ := ∑ X ∈ range (2^(S+1)), value n S X

def evaluate (n : ℕ) (durations : Finset ℕ) : ℚ :=
  ∑ S ∈ durations, row n S/2^(S+1)

lemma height_cast (S X : ℕ) : (height S X : ℝ) = biasTerm X S := by
  rw [biasTerm,flow_bits X le_rfl,height]
  push_cast
  rfl

variable {n S X : ℕ}

lemma accepts_iff (hn : 0 < n) (hb : X < 2^(S+1)) :
    accepts n S X = true ↔ X ∈ base n S := by
  rw [base_iff hn,and_iff_right (show X < N (S+1) from hb),accepts,decide_eq_true_eq]
  rw [← Rat.cast_inj (α := ℝ),← Rat.cast_lt (K := ℝ),height_cast,maximum_cast,maximum_cast]
  constructor
  · rintro ⟨hx,hc,ho,he,hl⟩
    have hs := time_eq hx hc ho
    rw [retained,growth,intercept,hs,clock hx hn hc ho]
    exact ⟨⟨hx,he,hl,by rw [zero_mul]; exact sub_nonneg.mpr hl.le⟩,rfl⟩
  rintro ⟨hr,hs⟩
  obtain ⟨he,hc⟩ := time_data hr.1 n
  have ho := odd_at hr.1 n
  rw [hs] at he hc ho
  have h := hr.2
  rw [intercept,hs,← he] at h
  exact ⟨hr.1,hc,ho,h.1,h.2.1⟩

lemma value_cast (hn : 0 < n) (hb : X < 2^(S+1)) :
    (value n S X : ℝ) = if X ∈ base n S then margin n X else 0 := by
  by_cases h : X ∈ base n S
  · have h' := (accepts_iff hn hb).mpr h
    obtain ⟨_,hr,hs⟩ := (base_iff hn).mp h
    rw [value,ite_eq_left h',ite_eq_left h,margin_eq hr,actual_growth hr.1,intercept,
        ← (time_data hr.1 n).1,hs]
    push_cast
    rw [height_cast,maximum_cast]
  simp [value,h,show accepts n S X ≠ true from mt (accepts_iff hn hb).mp h]

lemma row_cast (hn : 0 < n) (S : ℕ) : (row n S : ℝ) = total n S := by
  have he : (range (2^(S+1))).filter (fun X => X ∈ base n S) = base n S := by
    ext X
    rw [mem_filter,mem_range,and_iff_right_of_imp]
    intro hx
    exact ((base_iff hn).mp hx).1
  rw [row,Rat.cast_sum,Energy.total,← he,sum_filter]
  exact sum_congr rfl fun X h => value_cast hn (mem_range.mp h)

theorem evaluate_cast (hn : 0 < n) (D : ℝ) :
    (evaluate n (Band.slots D n) : ℝ) = coefficient D n := by
  rw [evaluate,Rat.cast_sum,coefficient]
  apply sum_congr rfl
  intro S _
  rw [mean,N]
  push_cast
  rw [row_cast hn]

end Collatz.B2.Exact
