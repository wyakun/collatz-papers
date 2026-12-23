module

public import Collatz.Bridge.Majorant

/-!
# Summing the ballot bound over a bounded strip
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Classical Rates

noncomputable section

def stripCost (q A : ℝ) := (⌊A⌋₊+1:ℕ) * ballotCost q A

lemma strip_pos {q A : ℝ} (hq : Bias q) (ha : 0 ≤ A) : 0 < stripCost q A :=
  mul_pos (by positivity) (cost_pos hq ha)

namespace Line

variable {D : Line} {n : ℕ} {x y A : ℝ}

def strip (D : Line) (n : ℕ) (x : ℝ) := (D.levels n).filter (fun u => 0 ≤ u ∧ u < x)

lemma mem_strip : y ∈ D.strip n x ↔ y ∈ D.levels n ∧ 0 ≤ y ∧ y < x := mem_filter

lemma spaced (hD : D.Regular) (hx : x ∈ D.levels n) (hy : y ∈ D.levels n)
    (h : |x-y| < 1) : x=y := by
  obtain ⟨k,hk⟩ := level_compatible hx
  obtain ⟨l,hl⟩ := level_compatible hy
  rw [hk,hl,← mul_sub,sub_sub_sub_cancel_right,hD.abs] at h
  have ht : |k-l| < 1 := by exact_mod_cast h
  rw [abs_lt] at ht
  rw [show k=l by omega] at hk
  exact hk.trans hl.symm

lemma strip_card (hD : D.Regular) (hx : x ≤ A) (n : ℕ) :
    (D.strip n x).card ≤ ⌊A⌋₊+1 := by
  apply le_trans _ (card_range (⌊A⌋₊+1)).le
  apply card_le_card_of_injOn (fun u => ⌊u⌋₊)
  · intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (((mem_strip.mp hu).2.2).le.trans hx)))
  · intro u hu v hv he
    obtain ⟨h₁,h₂,_⟩ := mem_strip.mp hu
    obtain ⟨h₃,h₄,_⟩ := mem_strip.mp hv
    have hf : (⌊u⌋₊:ℝ) = ⌊v⌋₊ := by exact_mod_cast he
    apply spaced hD h₁ h₃
    rw [abs_lt]
    constructor <;> linarith [Nat.floor_le h₂,Nat.floor_le h₄,
      Nat.lt_floor_add_one u,Nat.lt_floor_add_one v]

def part (D : Line) (x : ℝ) (j : ℕ) := ∑ u ∈ D.strip j x, D.Q D.q j u

lemma part_nonneg (hD : D.Regular) (x : ℝ) (n : ℕ) : 0 ≤ D.part x n :=
  sum_nonneg fun _ _ => Q_nonneg hD _ _

lemma part_le (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (n : ℕ) :
    D.part x n ≤ stripCost D.q A * decay n := by
  have hh := cost_pos hD.1 ha
  calc
    _ ≤ ∑ _u ∈ D.strip n x, ballotCost D.q A * decay n := by
      apply sum_le_sum
      intro u hu
      obtain ⟨_,hu₁,hu₂⟩ := mem_strip.mp hu
      exact Q_upper hD hu₁ (hu₂.le.trans hx) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,stripCost,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (strip_card hD hx n))
        (mul_nonneg hh.le (decay_pos n).le)

lemma part_sum (hD : D.Regular) (x : ℝ) : Summable (D.part x) :=
  (decay_sum.mul_left (stripCost D.q |x|)).of_nonneg_of_le
    (part_nonneg hD x) (part_le hD (abs_nonneg _) (le_abs_self x))

def U (D : Line) (x : ℝ) := ∑' j, D.part x j

lemma U_nonneg (hD : D.Regular) (x : ℝ) : 0 ≤ D.U x := tsum_nonneg (part_nonneg hD x)

lemma U_bound (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) :
    D.U x ≤ stripCost D.q A * ∑' n, decay n := by
  rw [← tsum_mul_left]
  exact (part_sum hD x).tsum_le_tsum (part_le hD ha hx) (decay_sum.mul_left _)

lemma U_zero (D : Line) (hx : x ≤ 0) : D.U x = 0 := by
  have he (j : ℕ) : D.strip j x = ∅ := by
    ext u
    simp only [mem_strip,notMem_empty,iff_false]
    intro h
    exact not_lt.mpr (hx.trans h.2.1) h.2.2
  simp [U,part,he]

end Line

end

end Collatz.Bridge
