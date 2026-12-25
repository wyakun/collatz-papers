module

public import Collatz.Watch.Kraft

/-!
# Periodic dependence on the initial frequency
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- A representative modulo the initial modulus suffices even after
a cut, since the later moduli divide the initial one. -/
def rep (g : Grid) (k : ℤ) : ℕ := (k % g.A 0).toNat

variable {g : Grid} {k k' : ℤ} {H : ℕ}

lemma rep_bound (g : Grid) (k : ℤ) : rep g k < (g.A 0).toNat := by
  have hp := (g.powers 0 0).pos.1
  have he := Int.emod_lt_of_pos k hp
  unfold rep
  omega

lemma rep_mod (g : Grid) (k : ℤ) : (rep g k:ℤ) ≡ k [ZMOD g.A 0] := by
  rw [rep,Int.toNat_of_nonneg (Int.emod_nonneg k (g.powers 0 0).pos.1.ne')]
  exact Int.mod_modEq _ _

lemma same_num (he : k ≡ k' [ZMOD g.A 0]) (i : ℕ) : g.num k i = g.num k' i := by
  have hd : g.A i ∣ g.A 0 := by
    induction i with
    | zero => exact dvd_refl _
    | succ j ih => exact dvd_trans (g.dec j) ih
  have hm := (he.of_dvd hd).mul_right (Int.gcdB (g.A i) (g.C i))
  unfold Grid.num numerator Collatz.Subspace.centered
  rw [show (k*Int.gcdB (g.A i) (g.C i)) % g.A i =
    k'*Int.gcdB (g.A i) (g.C i) % g.A i from hm]

lemma same_charge (hn : ∀ i, g.num k i = g.num k' i) (H : ℕ) :
    charge g k H = charge g k' H := by
  induction H using Nat.strong_induction_on generalizing g with
  | ind H ih =>
    have he : cut g k' H = cut g k H :=
      (Agree.at_cut ⟨fun _ _ => rfl,fun i _ => hn i⟩).mp rfl
    rcases lt_or_ge (cut g k H) (2*H) with h|h
    · rw [pay he h,pay rfl h]
      exact congrArg (_+·) (ih _ (less h) (fun i => hn (length (cut g k H)+i)))
    rw [free h,free (h.trans_eq he.symm)]

end

end Collatz.Watch
