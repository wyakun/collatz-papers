module

public import Collatz.Rees.Exchange
public import Collatz.Rees.Raw

/-!
# The changes in B, Z and W in the move 10 to 01

Only one position changes. The formulas involve the number and
rank of the ones, the total length and the position of the move.
They are independent of the other positions.
-/

@[expose] public section

namespace Collatz.Rees.Schedule

open Finset

structure Swap (F G : Schedule) (s i : ℕ) : Prop where
  inside : i < s
  length : G.E s = F.E s
  move : G.E i = F.E i + 1
  fixed : ∀ k, k < s → k ≠ i → G.E k = F.E k

def shifted (F : Schedule) (i : ℕ) (hi : F.E i + 1 < F.E (i+1)) : Schedule where
  E j := if j = i then F.E i + 1 else F.E j
  inc := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_right (Nat.succ_ne_self i)]
      exact hi
    rw [ite_eq_right e]
    split
    · next he =>
        have ht : j < i := by omega
        exact (F.inc ht).trans (Nat.lt_succ_self _)
    exact F.inc (Nat.lt_succ_self j)

variable {F G : Schedule} {s i : ℕ}

lemma shift_swap (hs : i < s) (hi : F.E i + 1 < F.E (i+1)) :
    Swap F (F.shifted i hi) s i := by
  refine ⟨hs,?_,?_,?_⟩
  · simp [shifted,hs.ne']
  · simp [shifted]
  intro k _ hk
  simp [shifted,hk]

lemma Swap.remaining (h : Swap F G s i) :
    F.L s i = G.L s i + 1 := by
  have ha := G.inc h.inside
  rw [h.length,h.move] at ha
  rw [L,L,h.length,h.move]
  omega

lemma Swap.tail (h : Swap F G s i) : 0 < G.L s i :=
  Nat.sub_pos_of_lt (G.inc h.inside)

theorem Swap.change_B (h : Swap F G s i) :
    (G.B s : ℤ) - F.B s = (M (s-(i+1)):ℤ) * N (F.E i) := by
  rw [B,B,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_range.mpr h.inside)]
  · rw [h.move,N_succ]
    push_cast
    ring
  intro k hk hn
  rw [h.fixed k (mem_range.mp hk) hn,sub_self]

theorem Swap.change_Z (h : Swap F G s i) :
    (G.Z s : ℤ) - F.Z s = (N (F.E i):ℤ) * deltaZ (i+1) (G.L s i) := by
  rw [Z,Z,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_range.mpr h.inside)]
  · rw [zTerm,zTerm,h.move,N_succ,h.remaining,deltaZ]
    push_cast
    ring
  intro k hk hn
  simp only [zTerm,L,h.length,h.fixed k (mem_range.mp hk) hn,sub_self]

theorem Swap.change_W (h : Swap F G s i) :
    (G.W s : ℤ) - F.W s = (M (s-(i+1)):ℤ) * deltaW (i+1) (G.L s i) := by
  rw [W,W,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_range.mpr h.inside)]
  · rw [wTerm,wTerm,h.remaining,deltaW]
    push_cast
    ring
  intro k hk hn
  simp only [wTerm,L,h.length,h.fixed k (mem_range.mp hk) hn,sub_self]

theorem Swap.bound_Z (h : Swap F G s i) :
    2 * |(G.Z s:ℤ)-F.Z s| < (N (F.E s):ℤ) := by
  rw [h.change_Z,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
    mul_left_comm,F.split s i h.inside.le,h.remaining,Nat.cast_mul]
  exact mul_lt_mul_of_pos_left (Z_balanced (Nat.succ_pos _) h.tail) (by exact_mod_cast N_pos _)

theorem Swap.bound_W (h : Swap F G s i) :
    2 * |(G.W s:ℤ)-F.W s| < (M s:ℤ) := by
  rw [h.change_W,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
    mul_left_comm,M_split h.inside,Nat.cast_mul]
  exact mul_lt_mul_of_pos_left (W_balanced _ _) (by exact_mod_cast M_pos _)

theorem Swap.independent (h : Swap F G s i) {A B : Schedule} (h' : Swap A B s i)
    (hs : F.E s = A.E s) (hi : F.E i = A.E i) :
    (G.Z s:ℤ) - F.Z s = B.Z s - (A.Z s:ℤ) ∧
    (G.W s:ℤ) - F.W s = B.W s - (A.W s:ℤ) := by
  rw [h.change_Z,h'.change_Z,h.change_W,h'.change_W]
  simp only [L,h.length,h.move,h'.length,h'.move,hs,hi,and_self]

end Collatz.Rees.Schedule
