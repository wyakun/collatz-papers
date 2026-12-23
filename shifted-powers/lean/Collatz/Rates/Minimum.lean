module

public import Collatz.Rates.Words

/-!
# Counting admissible starting points

Scan the heights from right to left. A suitably capped running minimum
can increase only at a good cyclic starting point.
-/

@[expose] public section

namespace Collatz.Rates

open Finset

private noncomputable def low (f : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => x
  | r+1, i => min (f i) (low f x r (i+1))

private lemma low_cap (f : ℕ → ℝ) (x : ℝ) (r i : ℕ) : low f x r i ≤ x := by
  induction r generalizing i with
  | zero => exact le_refl _
  | succ r ih =>
    rw [low]
    exact min_le_of_right_le (ih _)

private lemma low_le {f : ℕ → ℝ} {x : ℝ} {r i j : ℕ} (hx : x ≤ f (i+r))
    (hi : i ≤ j) (hj : j ≤ i+r) : low f x r i ≤ f j := by
  induction r generalizing i with
  | zero =>
    have he : j = i := by omega
    simpa [he,low] using hx
  | succ r ih =>
    rw [low]
    by_cases h : j = i
    · exact min_le_of_left_le (by rw [h])
    apply min_le_of_right_le
    exact ih (by rwa [show i+1+r = i+(r+1) by omega]) (by omega) (by omega)

/-- If steps are at most one, final height bounds below the number of
cyclic readings with nonnegative partial sums. -/
theorem minimum_count {n : ℕ} (f : ℕ → ℝ) (hf : f 0 = 0)
    (hs : ∀ i, i < n → f (i+1) ≤ f i+1) (I : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ I i)
    (h1 : ∀ i : Fin n, (∀ j, i.val ≤ j → j ≤ n → f i ≤ f j) →
        (∀ j, j ≤ n → f i ≤ f n + f j) → 1 ≤ I i) :
    f n ≤ ∑ i, I i := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image (range (n+1)) f ⟨0,mem_range.mpr (by omega)⟩
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  let x := f n + f k
  have hx : x ≤ f n := by
    have hk0 := hmin 0 (mem_range.mpr (by omega))
    unfold x
    linarith
  let V (i : ℕ) := low f x (n-i) i
  have hv (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) : V i ≤ f j :=
    low_le (by rwa [show i+(n-i) = n by omega]) hi (by omega)
  have hn : V n = x := by simp [V,low]
  have hstep (i : Fin n) : V (i.val+1) - V i.val ≤ I i := by
    have he : V i = min (f i) (V (i.val+1)) := by
      unfold V
      rw [show n-i.val = (n-(i.val+1))+1 by omega,low]
    rcases le_total (V (i.val+1)) (f i) with h|h
    · rw [he,min_eq_right h,sub_self]
      exact h0 _
    have he' := he.trans (min_eq_left h)
    refine le_trans ?_ (h1 i ?_ ?_)
    · rw [he']
      exact sub_le_iff_le_add'.mpr ((hv _ _ le_rfl i.isLt).trans (hs _ i.isLt))
    · intro j hi hj
      rw [← he']
      exact hv _ _ hi hj
    intro j hj
    rw [← he']
    exact (low_cap f x _ _).trans
      (add_le_add_right (hmin j (mem_range.mpr (by omega))) _)
  have hsum := sum_le_sum (s := univ) (fun i _ => hstep i)
  rw [Fin.sum_univ_eq_sum_range (fun i => V (i+1) - V i),sum_range_sub,hn] at hsum
  unfold x at hsum
  linarith only [hv 0 k (Nat.zero_le _) hkn,hsum]

end Collatz.Rates
