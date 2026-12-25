module

public import Collatz.MarkSpacing.Cost

/-!
# A schedule of real levels fixed by the future word
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

abbrev Future (n : ℕ) := Bits (2*depth n)

def goal (i : ℕ) := (i:ℝ) * log 4

lemma goal_mono : Monotone goal := fun _ _ h =>
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) log4_pos.le

lemma goal_exp (i : ℕ) : exp (goal i) = 4^i := by
  rw [goal,exp_nat_mul,exp_log (by norm_num)]

variable {n : ℕ}

def walk (y : Future n) (j : ℕ) := position A B y j

def Fast (y : Future n) := ∃ j ≤ depth n, goal (12*n) ≤ walk y j

def Alarm (y : Future n) (i j : ℕ) := depth n ≤ j ∨ goal i ≤ walk y j

lemma alarm_exists (y : Future n) (i : ℕ) : ∃ j, Alarm y i j :=
  ⟨depth n,Or.inl le_rfl⟩

def mark (y : Future n) (i : ℕ) := Nat.find (alarm_exists y i)

lemma mark_le {y : Future n} {i j : ℕ} (h : Alarm y i j) :
    mark y i ≤ j := Nat.find_min' (alarm_exists y i) h

lemma mark_bound (y : Future n) (i : ℕ) : mark y i ≤ depth n :=
  mark_le (Or.inl le_rfl)

lemma prior {y : Future n} {i j : ℕ} (hj : j < mark y i) : walk y j < goal i :=
  lt_of_not_ge (fun h => hj.not_ge (mark_le (Or.inr h)))

lemma mark_zero (y : Future n) : mark y 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact mark_le (Or.inr (by simp [goal,walk,position]))

lemma reached {y : Future n} (hy : Fast y) {i : ℕ} (hi : i ≤ 12*n) :
    goal i ≤ walk y (mark y i) := by
  obtain ⟨j,hj,hs⟩ := hy
  have he := (goal_mono hi).trans hs
  have hm := mark_le (y:=y) (i:=i) (j:=j) (Or.inr he)
  rcases Nat.find_spec (alarm_exists y i) with ht|ht
  · change depth n ≤ mark y i at ht
    rwa [show mark y i = j by omega]
  exact ht

end

end Collatz.RealWindow
