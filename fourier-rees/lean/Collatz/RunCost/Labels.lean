module

public import Collatz.RunCost.Sum

/-!
# Decoding the interior carries
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

variable {n j : ℕ} {w w' : ℕ → Bool} {d d' : ℕ → ℤ}

def digit (x : ℤ) := Fin.ofNat 19 (x+9).toNat

lemma decode {x y : ℤ} (hx : |x| ≤ 9) (hy : |y| ≤ 9) (he : digit x = digit y) : x = y := by
  have e := congrArg Fin.val he
  change (x+9).toNat%19 = (y+9).toNat%19 at e
  rw [abs_le] at hx hy
  omega

def encode (n : ℕ) (w : ℕ → Bool) (d : ℕ → ℤ) : Record n :=
  fun i => if w i then some (digit (d (i.val-1)),digit (d i)) else none

lemma marks (w : ℕ → Bool) (d : ℕ → ℤ) (hj : j < n) :
    marked (encode n w d) j = w j := by
  rw [marked,dite_eq_left hj]
  simp only [encode]
  cases w j <;> rfl

theorem price_exact (n : ℕ) (w : ℕ → Bool) (d : ℕ → ℤ) :
    cost (marked (encode n w d)) n = cost w n :=
  cost_eq (fun _ hj => marks w d hj)

structure Valid (n : ℕ) (w : ℕ → Bool) (d : ℕ → ℤ) : Prop where
  size : ∀ j < n, |d j| ≤ 9
  black : ∀ j, j+1 < n → w j = false → w (j+1) = false → d j = 0

theorem recover (h : Valid n w d) (h' : Valid n w' d') (e : encode n w d = encode n w' d')
    (hj : j+1 < n) : d j = d' j := by
  have c (i : ℕ) (hi : i < n) : w i = w' i := by rw [← marks w d hi, e, marks w' d' hi]
  have a (i : ℕ) (hi : i < n) (hw : w i = true) :
      digit (d (i-1)) = digit (d' (i-1)) ∧ digit (d i) = digit (d' i) := by
    have ha := congrFun e ⟨i,hi⟩
    simpa only [encode,← c i hi,hw,ite_true,Option.some.injEq,Prod.mk.injEq] using ha
  have hj' : j < n := by omega
  by_cases hw : w j = true
  · exact decode (h.size j hj') (h'.size j hj') (a j hj' hw).2
  by_cases hw' : w (j+1) = true
  · exact decode (h.size j hj') (h'.size j hj') (a (j+1) hj hw').1
  rw [h.black j hj (by simpa using hw) (by simpa using hw'),
    h'.black j hj (by rw [← c j hj']; simpa using hw) (by rw [← c _ hj]; simpa using hw')]

end

end Collatz.RunCost
