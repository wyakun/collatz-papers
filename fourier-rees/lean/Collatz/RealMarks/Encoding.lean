module

public import Collatz.RealMarks.Rounding

/-!
# A finite alphabet at each mark
-/

@[expose] public section

namespace Collatz.RealMarks

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)

noncomputable section

structure Schedule (a : ℕ → ℝ) (l : ℕ) : Prop where
  zero : a 0 = 1
  pos : ∀ j ≤ l, 0 < a j
  next : ∀ j < l, a (j+1) ≤ 9*a j
  last : (4:ℝ)^l ≤ a l

variable {a : ℕ → ℝ} {l i : ℕ} {x : ℝ}

abbrev Code (l : ℕ) := Fin l → Fin 16

def letter (d : ℤ) : Fin 16 := ⟨(d+7).toNat%16,Nat.mod_lt _ (by decide)⟩

lemma read_letter {d e : ℤ} (hd : |d| ≤ 6) (he : |e| ≤ 6)
    (h : letter d = letter e) : d = e := by
  simp only [letter,Fin.mk.injEq] at h
  rw [abs_le] at hd he
  omega

def code (a : ℕ → ℝ) (l : ℕ) (x : ℝ) : Code l :=
  fun j => letter (slip (a j) (a (j.val+1)) x)

def fine (c : Fin 16) : ℕ := if c = letter 0 then 0 else 1

lemma Schedule.valid (s : Schedule a l) (hj : i < l) (x : ℝ) :
    |slip (a i) (a (i+1)) x| ≤ 6 :=
  slip_bound (s.pos i hj.le) (s.pos _ hj).le (s.next i hj) x

lemma Schedule.paid (s : Schedule a l) (j : Fin l) (x : ℝ) :
    fine (code a l x j) ≤ white (a j * x) + white (a (j.val+1)*x) := by
  by_cases hx : white (a j*x) = 0 ∧ white (a (j.val+1)*x) = 0
  · have h := slip_free (s.pos j j.isLt.le) (s.pos _ j.isLt).le (s.next j j.isLt) hx.1 hx.2
    simp [fine,code,h]
  rw [fine]
  split <;> omega

end

end Collatz.RealMarks
