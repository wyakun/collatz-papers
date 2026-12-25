module

public import Collatz.Rees.Endpoints
public import Collatz.Squares.Itinerary

/-!
# Recovering the prescribed Syracuse itinerary

An additional odd endpoint turns the parity word of the shortcut
map into a specification of all waiting times, including the last.
The exponent here is the actual factorization exponent at two.
-/

@[expose] public section

namespace Collatz.Rees.Schedule

open Function Squares.Distances

def Prescribed (F : Schedule) (s x : ℕ) :=
  x%2 = 1 ∧ ∀ i, i < s → exponent (U^[i] x) = F.gap i

variable {F : Schedule} {s x k : ℕ}

theorem Prescribed.pair (h : F.Prescribed s x) (h0 : F.E 0 = 0) (hk : k ≤ s) :
    N (F.E k) * U^[k] x = M k * x + F.B k := by
  induction k with
  | zero => simp [h0,N,M]
  | succ k ih =>
    have ha : N (F.gap k) * U (U^[k] x) = 3 * U^[k] x + 1 := by
      rw [← h.2 k hk]
      exact exponent_eq _
    rw [F.next k,N_add,iterate_succ_apply',Nat.mul_assoc,ha,F.B_succ,M_succ]
    linarith only [ih (by omega)]

theorem Prescribed.end_eq (h : F.Prescribed s x) (h0 : F.E 0 = 0) :
    F.Follows s x ∧ T^[F.E s] x = U^[s] x :=
  realizes (h.pair h0 le_rfl)

lemma Follows.next_odd (h : F.Follows s x) (he : T^[F.E s] x % 2 = 1)
    (hk : k < s) : T^[F.E (k+1)] x % 2 = 1 := by
  rcases Nat.eq_or_lt_of_le (show k+1 ≤ s from hk) with e|e
  · rw [e,he]
  exact h.at_one e

theorem Follows.syr (h : F.Follows s x) (h0 : F.E 0 = 0)
    (he : T^[F.E s] x % 2 = 1) (hk : k ≤ s) :
    U^[k] x = T^[F.E k] x := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega)]
    exact (step_values (h.gap_value hk) (h.next_odd he hk)).1

theorem prescribed_iff (h0 : F.E 0 = 0) (hs : 0 < s) :
    F.Prescribed s x ↔ F.Follows s x ∧ T^[F.E s] x % 2 = 1 := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := h.end_eq h0
    refine ⟨ha,?_⟩
    rw [hb]
    obtain _|k := s
    · omega
    rw [iterate_succ_apply']
    exact odd_part _
  rintro ⟨h,he⟩
  refine ⟨h.starts_odd h0 hs,?_⟩
  intro i hi
  rw [h.syr h0 he hi.le]
  exact (step_values (h.gap_value hi) (h.next_odd he hi)).2

end Collatz.Rees.Schedule
