module

public import Collatz.Rees.RightStep

/-!
# Reaching an odd representative in bounded time

For the threshold 10⁻⁵, at most 27 letters are needed to make
U odd if enough ones remain. One may read j ones, then optionally
a zero. This deterministic statement is used in the compact range.
-/

@[expose] public section

namespace Collatz.Rees

variable {n i l : ℕ}

lemma forced_halving (hi : n+1 ≤ i)
    (he : ∀ j, j ≤ n → (2:ℤ) ∣ deltaW (i-j) (l+j))
    (hz : ∀ j, j < n → (2:ℤ) ∣ deltaW (i-j) (l+j+1)) :
    (N n:ℤ) * deltaW (i-n) (l+n) = deltaW i l := by
  induction n with
  | zero => simp [N]
  | succ n ih =>
    have hk : 0 < i-(n+1) := by omega
    have h : 2 * deltaW (i-(n+1)) (l+n+1) = deltaW (i-n) (l+n) := by
      apply even_exact hk (by omega) (he n (by omega))
      by_contra! hb
      have ht := even_fork hk (l := l+n)
      rw [show i-(n+1)+1 = i-n by omega] at ht
      exact (ht (he n (by omega)) hb).mp (hz n (by omega)) (he (n+1) le_rfl)
    rw [show N (n+1) = N n*2 from N_add n 1,Nat.cast_mul,Nat.cast_ofNat,
      mul_assoc,← Nat.add_assoc,h]
    exact ih (by omega) (fun j hj => he j (by omega)) (fun j hj => hz j (by omega))

theorem opportunity (hi : 29 ≤ i) (hwhite : (M i:ℤ) < 100000 * |deltaW i l|) :
    (∃ j, j ≤ 27 ∧ ¬(2:ℤ) ∣ deltaW (i-j) (l+j)) ∨
    (∃ j, j < 27 ∧ ¬(2:ℤ) ∣ deltaW (i-j) (l+j+1)) := by
  by_contra! h
  have he := forced_halving (by omega : 27+1 ≤ i) h.1 h.2
  have hh : M i = M 27 * M (i-27) := by rw [← M_add,Nat.add_sub_of_le (by omega)]
  rw [← he,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),hh,Nat.cast_mul] at hwhite
  have hsmall := W_balanced (i-27) (l+27)
  have hn : (N 27:ℤ) = 134217728 := by decide
  have hm : (M 27:ℤ) = 7625597484987 := by decide
  rw [hn,hm] at hwhite
  have hp := abs_nonneg (deltaW (i-27) (l+27))
  linarith only [hwhite,hsmall,hp]

end Collatz.Rees
