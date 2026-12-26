module

public import Records.Bellman

/-! The finite comparison needs only the last m gaps to evaluate H_m. -/

@[expose] public section

namespace Collatz.B2

open Finset

variable {x y z w n a : ℕ}

lemma legal_iff_of_mod (h : y ≡ z [MOD 3^(n+1)]) (a : ℕ) :
    legal y a ↔ legal z a := by
  have ht : 2^a*y % 3 = 2^a*z % 3 :=
    (h.mul_left (2^a)).of_dvd (by rw [Nat.pow_succ]; exact dvd_mul_left _ _)
  unfold legal
  rw [ht]

lemma prev_mod (h : y ≡ z [MOD 3^(n+1)]) (ha : legal y a) :
    prev y a ≡ prev z a [MOD 3^n] := by
  have he := h.mul_left (2^a)
  rw [(legal_step ha).2,(legal_step ((legal_iff_of_mod h a).mp ha)).2,pow_succ'] at he
  exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 3≠0)).mp (he.add_right_cancel' 1)

theorem table_period (h : y ≡ z [MOD 3^n]) : table n y = table n z := by
  induction n generalizing y z with
  | zero => rfl
  | succ n ih =>
    have he : entry (table n) y = entry (table n) z := by
      funext a
      by_cases ha : legal y a
      · rw [entry,entry,ite_eq_left ha,ite_eq_left ((legal_iff_of_mod h a).mp ha),
          ih (prev_mod h ha)]
      have hb := mt (legal_iff_of_mod h a).mpr ha
      rw [entry,entry,ite_eq_right ha,ite_eq_right hb]
    rw [table,table,he]

/-- Two odd histories with the same final gaps have the same endpoint
class at the corresponding precision, independent of their starts. -/
inductive SameGaps : ℕ → ℕ → ℕ → Prop
  | nil (x y : ℕ) : SameGaps 0 x y
  | snoc {n x y z w a : ℕ} (h : SameGaps n x y)
      (e : 2^a*z=3*x+1) (e' : 2^a*w=3*y+1) : SameGaps (n+1) z w

lemma SameGaps.modEq (h : SameGaps n x y) : x ≡ y [MOD 3^n] := by
  induction h with
  | nil => simp [Nat.ModEq,Nat.mod_one]
  | @snoc n x y z w a _ e e' ih =>
    have hp : Nat.Coprime (3^(n+1)) (2^a) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    apply Nat.ModEq.cancel_left_of_coprime hp
    rw [e,e',pow_succ']
    exact ((Nat.ModEq.mul_left_cancel_iff' (by decide : 3≠0)).mpr ih).add_right 1

theorem SameGaps.table_eq (h : SameGaps n x y) : table n x = table n y :=
  table_period h.modEq

end Collatz.B2
