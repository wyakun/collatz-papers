module

public import Collatz.Moment.Branches

/-!
# Recovering a character by two substitutions and one lift
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

namespace Cuts

variable (G : Cuts) {k k' h n : ℕ}

theorem read_left (he : ∀ j < h, G.forward k j = G.forward k' j)
    (hs : G.Z k h = G.Z k' h) : G.Z k 0 = G.Z k' 0 := by
  induction h with
  | zero => exact hs
  | succ h ih =>
    apply ih (fun j hj => he j (by omega))
    have e := G.forward_eq k h
    rw [he h (by omega),G.forward_eq,hs] at e
    exact (sub_right_inj.mp e).symm

theorem read_right (hh : h ≤ n)
    (he : ∀ j, h ≤ j → j < n → G.backward k j = G.backward k' j)
    (hs : G.W k n = G.W k' n) : G.W k h = G.W k' h := by
  induction n, hh using Nat.le_induction with
  | base => exact hs
  | succ n hn ih =>
    apply ih (fun j hj hu => he j hj (by omega))
    have e := G.backward_eq k n
    rw [he n hn (by omega),G.backward_eq,hs] at e
    exact (sub_left_inj.mp e).symm

theorem same_start (hk : k < G.A 0) (hk' : k' < G.A 0) (he : G.Z k 0 = G.Z k' 0) :
    k=k' := by
  have hz := G.Z_mod k 0
  rw [he] at hz
  have hh := hz.symm.trans (G.Z_mod k' 0)
  have he' : k * G.B 0 ≡ k' * G.B 0 [MOD G.A 0] :=
    Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_mul] using hh)
  have hc : (G.A 0).Coprime (G.B 0) := by
    have h := (G.powers 0).coprime
    rwa [Int.gcd_natCast_natCast] at h
  exact (Nat.ModEq.cancel_right_of_coprime hc he').eq_of_lt_of_lt hk hk'

lemma same_end (he : k % (G.U*G.A n) = k' % (G.U*G.A n)) :
    G.W k n = G.W k' n := by
  have h : k ≡ k' [MOD G.U*G.A n] := he
  have hh := (Int.natCast_modEq_iff.mpr h).mul_right (G.B n:ℤ)
  rw [Nat.cast_mul] at hh
  have hw := ((G.W_mod k n).trans hh).trans (G.W_mod k' n).symm
  have h₁ := G.W_size k n
  have h₂ := G.W_size k' n
  exact (sub_eq_zero.mp (multiple_vanish hw.dvd (by rw [abs_lt]; omega))).symm

theorem recover (hk : k < G.A 0) (hk' : k' < G.A 0) (hh : h ≤ n)
    (hl : ∀ j < h, G.forward k j = G.forward k' j)
    (hr : ∀ j, h ≤ j → j < n → G.backward k j = G.backward k' j)
    (ht : G.tag k h = G.tag k' h)
    (he : k % (G.U*G.A n) = k' % (G.U*G.A n)) :
    k = k' :=
  G.same_start hk hk' (G.read_left hl
    (G.same_lift (G.read_right hh hr (G.same_end he)) ht))

end Cuts

end

end Collatz.Moment
