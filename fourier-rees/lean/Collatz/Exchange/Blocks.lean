module

public import Collatz.Exchange.Deviation

/-!
# Disjoint segments at geometric scales
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

/-- Positions and pairs are both numbered from zero, from right to left. -/
structure Cut where
  start : ℕ
  pairs : ℕ

def Cut.stop (c : Cut) := c.start + 2*c.pairs

def Spaced (n r : ℕ) (C : ℕ → Cut) :=
  (∀ i < r, (C i).stop ≤ n) ∧
    ∀ i < r, ∀ j < i, (C j).stop ≤ (C i).start

def level (n i : ℕ) := n / 2^(i+2)

def piece (n i : ℕ) : Cut := ⟨n-4*level n i,level n i⟩

variable {n i j r : ℕ}

lemma level_size (n i : ℕ) : 4*level n i ≤ n := by
  rw [level,pow_add,show (2:ℕ)^2=4 by decide,← Nat.div_div_eq_div_mul]
  exact (Nat.mul_div_le _ _).trans (Nat.div_le_self _ _)

lemma start_piece (n i : ℕ) : (piece n i).start + 4*level n i = n :=
  Nat.sub_add_cancel (level_size n i)

lemma stop_piece (n i : ℕ) : (piece n i).stop + 2*level n i = n := by
  have h := start_piece n i
  simp only [Cut.stop,piece] at *
  omega

lemma level_drop (n : ℕ) (hj : j < i) : 2*level n i ≤ level n j := by
  rw [level,level, Nat.le_div_iff_mul_le (by positivity)]
  rw [mul_right_comm]
  have hu : 2*2^(j+2) ≤ 2^(i+2) := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_right _ hu).trans (Nat.mul_div_le _ _)

theorem pieces (n r : ℕ) : Spaced n r (piece n) := by
  constructor
  · intro i _
    have hh := stop_piece n i
    omega
  intro i _ j hj
  have h₁ := stop_piece n j
  have h₂ := start_piece n i
  have h₃ := level_drop n hj
  omega

def margin (r : ℕ) : ℝ := 1 / (16*2^(r+1))

lemma margin_pos (r : ℕ) : 0 < margin r := by unfold margin; positivity

lemma margin_small (r : ℕ) : margin r ≤ 1/2 := by
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r+1)
  rw [margin,div_le_iff₀ (by positivity)]
  linarith

end

end Collatz.Exchange
