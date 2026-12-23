module

public import Collatz.Fluctuations.Lengths

/-!
# A strict barrier for reversed bits
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

def Below (u : ℝ) {n : ℕ} (w : Bits n) : Prop :=
  ∀ i, i ≤ n → height slope 1 w i < u

def avoid (q u : ℝ) (n : ℕ) := prob q (fun w : Bits n => Below u w)

def crossFree (q u : ℝ) (z n : ℕ) :=
  prob q (fun w : Bits n => zc w = z ∧ Below u w)

variable {q u : ℝ} {n z : ℕ}

lemma Below.pos {w : Bits n} (h : Below u w) : 0 < u := by
  simpa using h 0 (Nat.zero_le _)

theorem below_step (hu : 0 < u) (b : Bool) (w : Bits n) :
    Below u (startBit b w) ↔ Below (u+slope-b.toNat) w := by
  constructor
  · intro h i hi
    have hh := h (i+1) (by omega)
    rw [height_step b w hi] at hh
    linarith
  intro h i hi
  cases i with
  | zero => simpa using hu
  | succ i =>
    rw [height_step b w (by omega)]
    linarith only [h i (by omega)]

lemma avoid_bounds (hq : Bias q) (u : ℝ) (n : ℕ) :
    0 ≤ avoid q u n ∧ avoid q u n ≤ 1 := ⟨prob_nonneg hq _,prob_le_one hq _⟩

lemma avoid_zero (q : ℝ) (hu : 0 < u) : avoid q u 0 = 1 := by
  have h (w : Bits 0) : Below u w := by
    intro i hi
    rw [show i = 0 by omega,height_zero]
    exact hu
  simp [avoid,h]

lemma avoid_closed (q : ℝ) (hu : u ≤ 0) (n : ℕ) : avoid q u n = 0 :=
  prob_empty q fun _ h => hu.not_gt h.pos

lemma avoid_step (q : ℝ) (hu : 0 < u) (n : ℕ) :
    avoid q u (n+1) = q*avoid q (u+slope-1) n + (1-q)*avoid q (u+slope) n := by
  simp only [avoid,prob_step,below_step hu,Bool.toNat_true,Bool.toNat_false,
    Nat.cast_zero,Nat.cast_one,sub_zero]

lemma cross_nonneg (hq : Bias q) (u : ℝ) (z n : ℕ) : 0 ≤ crossFree q u z n :=
  prob_nonneg hq _

lemma cross_bound (hq : Bias q) (u : ℝ) (z n : ℕ) :
    crossFree q u z n ≤ hit q z n := prob_mono hq fun _ h => h.1

lemma cross_closed (q : ℝ) (hu : u ≤ 0) (z n : ℕ) : crossFree q u z n = 0 :=
  prob_empty q fun _ h => hu.not_gt h.2.pos

lemma cross_start (q : ℝ) (hu : 0 < u) (z : ℕ) :
    crossFree q u z 0 = hit q z 0 := by
  apply prob_congr
  intro w
  refine and_iff_left (fun i hi => ?_)
  rw [show i = 0 by omega,height_zero]
  exact hu

end

end Collatz.Reversal
