module

public import Collatz.Watch.Coding

/-!
# Exact restart of the grid on a fresh word
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {n m j : ℕ}

lemma ones_last (w : Bits n) (hj : n ≤ j) : ones w j = count w := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [ones,sum_range_succ,dite_eq_right (by omega),add_zero]
    exact ih

lemma ones_after (x : Bits m) (y : Bits n) (j : ℕ) :
    ones (Fin.append x y) (m+j) = count x + ones y j := by
  rcases le_total j n with h|h
  · exact ones_append_right x y h
  rw [ones_last _ (by omega),ones_last _ h,count_append]

lemma grid_ext {g g' : Grid} (a : ∀ i, g.A i = g'.A i)
    (c : ∀ i, g.C i = g'.C i) (z : ∀ i, g.gain i = g'.gain i) : g = g' := by
  cases g
  cases g'
  cases funext a
  cases funext c
  cases funext z
  rfl

theorem restart (u e : ℕ) (x : Bits (2*m)) (y : Bits n) :
    segment (grid u e (Fin.append x y)) m =
      grid (u-count x) (e+2*m) y := by
  apply grid_ext
  · intro i
    change (3:ℤ)^Exchange.height u (Fin.append x y) (m+i) = 3^Exchange.height (u-count x) y i
    rw [Exchange.height,Exchange.height,mul_add,ones_after,Nat.sub_sub]
  · intro i
    change (2:ℤ)^depth e (m+i) = 2^depth (e+2*m) i
    rw [depth,depth,mul_add,Nat.add_assoc]
  intro i
  change (grid u e (Fin.append x y)).gain (m+i) = _
  rw [gain,gain]

lemma prefix_eq (u e : ℕ) (k : ℤ) (x : Bits (2*m)) (y : Bits n) :
    Agree (grid u e (Fin.append x y)) (grid u e x) k k m := by
  have ha (i : ℕ) (hi : i ≤ m) :
      (grid u e (Fin.append x y)).A i = (grid u e x).A i := by
    change (3:ℤ)^Exchange.height u (Fin.append x y) i = 3^Exchange.height u x i
    rw [Exchange.height,Exchange.height,ones_append_left _ _ (Nat.mul_le_mul_left _ hi)]
  exact ⟨ha,fun i hi => by simp only [Grid.num,ha i hi]; rfl⟩

end

end Collatz.Watch
