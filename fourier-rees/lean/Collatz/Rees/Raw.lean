module

public import Collatz.Rees.Endpoints

/-!
# Raw sums, the reduced pair and the common quotient

The raw pair is itself a start and endpoint, with no parity
requirement on the endpoint. Its lift above the canonical pair
is identical on both sides. This identifies the unnormalised
digit sum in Rees's question before reducing it modulo 2^p.
-/

@[expose] public section

namespace Collatz.Rees.Schedule

open Finset Function

variable (F : Schedule)

def zTerm (s i : ℕ) := N (F.E i) * z (i+1) (F.L s i)

def wTerm (s i : ℕ) := M (s-(i+1)) * w (i+1) (F.L s i)

def Z (s : ℕ) := ∑ i ∈ range s, F.zTerm s i

def W (s : ℕ) := ∑ i ∈ range s, F.wTerm s i

def n (s : ℕ) := F.Z s % N (F.E s)

def u (s : ℕ) := F.W s % M s

def carry (s : ℕ) := F.Z s / N (F.E s)

variable {i s : ℕ}

lemma M_split (hi : i < s) : M s = M (s-(i+1)) * M (i+1) := by
  rw [← M_add,Nat.sub_add_cancel hi]

lemma zTerm_lt (hi : i < s) : F.zTerm s i < N (F.E s) := by
  rw [F.split s i hi.le]
  exact Nat.mul_lt_mul_of_pos_left (z_lt _ _) (N_pos _)

lemma term_identity (hi : i < s) :
    N (F.E s) * F.wTerm s i =
      M s * F.zTerm s i + M (s-(i+1)) * N (F.E i) := by
  rw [wTerm,zTerm,F.split s i hi.le,M_split hi]
  have h := congrArg (fun a => M (s-(i+1)) * N (F.E i) * a)
    (unit (Nat.succ_pos i) (F.L s i))
  simp only [Nat.succ_eq_add_one] at h
  linarith only [h]

theorem raw_pair (s : ℕ) :
    N (F.E s) * F.W s = M s * F.Z s + F.B s := by
  rw [Z,W,B,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ hi => F.term_identity (mem_range.mp hi))

theorem raw_digits (s p : ℕ) :
    F.W s + M s * (∑ i ∈ range s, block (i+1) (F.L s i) p) =
      N p * (∑ i ∈ range s, M (s-(i+1)) * w (i+1) (F.L s i + p)) := by
  rw [W,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [wTerm,M_split (mem_range.mp hi),mul_assoc,← mul_add,translated (Nat.succ_pos _)]
  ring

theorem digit_residue (s p : ℕ) :
    F.W s + M s * (∑ i ∈ range s, block (i+1) (F.L s i) p) ≡ 0 [MOD N p] :=
  Nat.modEq_zero_iff_dvd.mpr ⟨_,F.raw_digits s p⟩

lemma n_lt (s : ℕ) : F.n s < N (F.E s) := Nat.mod_lt _ (N_pos _)

lemma u_lt (s : ℕ) : F.u s < M s := Nat.mod_lt _ (M_pos _)

theorem n_follows (s : ℕ) : F.Follows s (F.n s) :=
  ((realizes (F.raw_pair s)).1.iff_mod _).mpr (Nat.mod_modEq _ _)

theorem Z_lift (s : ℕ) : F.Z s = F.n s + N (F.E s) * F.carry s :=
  (Nat.mod_add_div _ _).symm

lemma W_lift_iterate (s : ℕ) : F.W s = T^[F.E s] (F.n s) + M s * F.carry s := by
  have h := ((F.n_follows s).lift (F.carry s)).2
  rw [← F.Z_lift s,(realizes (F.raw_pair s)).2] at h
  exact h

theorem canonical_end (s : ℕ) : T^[F.E s] (F.n s) = F.u s := by
  rw [u,F.W_lift_iterate,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((F.n_follows s).end_lt (F.n_lt s))]

theorem W_lift (s : ℕ) : F.W s = F.u s + M s * F.carry s := by
  rw [F.W_lift_iterate,F.canonical_end]

theorem canonical_pair (s : ℕ) :
    N (F.E s) * F.u s = M s * F.n s + F.B s := by
  rw [← F.canonical_end]
  exact (F.n_follows s).affine le_rfl

theorem carry_lt (hs : 0 < s) : F.carry s < s := by
  apply Nat.div_lt_of_lt_mul
  rw [mul_comm]
  have h := sum_lt_sum_of_nonempty (show (range s).Nonempty from ⟨0,mem_range.mpr hs⟩)
    (fun i hi => F.zTerm_lt (mem_range.mp hi))
  simpa only [Z,sum_const,card_range,smul_eq_mul] using h

end Collatz.Rees.Schedule
