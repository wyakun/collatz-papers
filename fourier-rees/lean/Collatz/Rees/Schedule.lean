module

public import Collatz.Rees.Digits

/-!
# Positions of the ones and the affine constant

For a word with s ones, F.E i is the position of one number i+1
for i < s, and F.E s is the length. Only the finite prefix through
s is used. Taking F.E 0 = 0 gives the words of positive gaps.
-/

@[expose] public section

namespace Collatz.Rees

open Finset

lemma N_mono {i j : ℕ} (h : i ≤ j) : N i ≤ N j := Nat.pow_le_pow_right (by decide) h

lemma N_succ (i : ℕ) : N (i+1) = N i * 2 := N_add _ _
lemma M_succ (i : ℕ) : M (i+1) = M i * 3 := M_add _ _

lemma N_le_M (s : ℕ) : N s ≤ M s := Nat.pow_le_pow_left (by decide) _

structure Schedule where
  E : ℕ → ℕ
  inc : StrictMono E

namespace Schedule

def ofGaps (e : ℕ → ℕ) (he : ∀ i, 0 < e i) : Schedule where
  E s := ∑ i ∈ range s, e i
  inc := strictMono_nat_of_lt_succ fun n => by rw [sum_range_succ]; exact Nat.lt_add_of_pos_right (he n)

variable (F : Schedule)

def gap (i : ℕ) := F.E (i+1) - F.E i

lemma ofGaps_start (e : ℕ → ℕ) (he : ∀ i, 0 < e i) : (ofGaps e he).E 0 = 0 := by
  simp [ofGaps]

lemma ofGaps_gap (e : ℕ → ℕ) (he : ∀ i, 0 < e i) (i : ℕ) :
    (ofGaps e he).gap i = e i := by
  simp [gap,ofGaps,sum_range_succ]

lemma gap_pos (i : ℕ) : 0 < F.gap i := Nat.sub_pos_of_lt (F.inc (Nat.lt_succ_self _))

lemma next (i : ℕ) : F.E (i+1) = F.E i + F.gap i :=
  (Nat.add_sub_of_le (F.inc.monotone (Nat.le_succ _))).symm

def L (s i : ℕ) := F.E s - F.E i

lemma split (s i : ℕ) (hi : i ≤ s) : N (F.E s) = N (F.E i) * N (F.L s i) := by
  rw [← N_add,L,Nat.add_sub_of_le (F.inc.monotone hi)]

def B (s : ℕ) := ∑ i ∈ range s, M (s-(i+1)) * N (F.E i)

@[simp] lemma B_zero : F.B 0 = 0 := by simp [B]

lemma B_succ (s : ℕ) : F.B (s+1) = 3 * F.B s + N (F.E s) := by
  rw [B,sum_range_succ,B,mul_sum,Nat.sub_self,show M 0 = 1 from rfl,one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show s+1-(i+1) = s-(i+1)+1 by omega,M_succ]
  ring

lemma B_pos {s : ℕ} (hs : 0 < s) : 0 < F.B s := by
  obtain _|s := s
  · omega
  rw [B_succ]
  exact Nat.add_pos_right _ (N_pos _)

/-- The extremal bound is attained by a consecutive block of ones. -/
theorem B_bound (s : ℕ) :
    N s * (F.B s + N (F.E s)) ≤ M s * N (F.E s) := by
  induction s with
  | zero => simp [N,M]
  | succ s ih =>
    have hn : N (F.E s) * 2 ≤ N (F.E (s+1)) := by
      rw [← N_succ]
      exact N_mono (F.inc (Nat.lt_succ_self _))
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hn
    rw [B_succ,hu]
    calc
      _ = 6*(N s * (F.B s + N (F.E s))) + N (s+1)*u := by rw [N_succ]; ring
      _ ≤ 6*(M s * N (F.E s)) + M (s+1)*u :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_right _ (N_le_M _))
      _ = _ := by rw [M_succ]; ring

theorem B_small (s : ℕ) : N s * F.B s < M s * N (F.E s) :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (N_pos _))
    (N_pos _)) (F.B_bound s)

end Schedule

end Collatz.Rees
