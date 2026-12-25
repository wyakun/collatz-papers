module

public import Collatz.GapLaw.Probability

/-!
# A mixture bound for all nonnegative errors
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

def exc (s : ℕ) (d : Law) (u : ℝ) (n : ℕ) :=
  if small u s n then d.weight s n else 0

variable {s : ℕ} {ε u B c : ℝ} {d : Law}

theorem exceptional (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s) (hu : Margin ε u) :
    Summable (exc s d u) ∧ (∑' n, exc s d u n) ≤ cutBase ε u ^ s := by
  cases d with
  | fixed n =>
    have hx : ¬small u s n :=
      not_lt.mpr ((mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg s)).trans h)
    have hz : exc s (.fixed n) u = fun _ => 0 := by
      funext j
      by_cases hj : j = n
      · simp [exc,hj,hx]
      simp [exc,Law.weight,hj]
    rw [hz,tsum_zero]
    exact ⟨summable_zero,by unfold cutBase; positivity⟩
  | geometric μ =>
    change 1+ε ≤ μ at h
    exact ⟨bad_mass (show 1 < μ by linarith) hs u,lower_tail he h hs u⟩

theorem weighted_sum (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s)
    {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ B) :
    Summable (fun n => d.weight s n * f n) := by
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nn he h n) (hn n))
    (fun n => mul_le_mul_of_nonneg_left (hb n) (weight_nn he h n))
    ((weight_sum he hs h).summable.mul_right B)

theorem mixture (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s) (hu : Margin ε u)
    (hB : 0 ≤ B) (hc : 0 ≤ c) {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n ≤ B) (hg : ∀ n : ℕ, u*s ≤ n → f n ≤ c) :
    (∑' n, d.weight s n * f n) ≤ c + B * cutBase ε u ^ s := by
  have hx := exceptional he hs h hu
  have ha := (weight_sum he hs h).mul_right c
  have h' := hx.1.hasSum.mul_left B
  refine ((weighted_sum he hs h hn hb).tsum_le_tsum ?_ (ha.add h').summable).trans ?_
  · intro n
    have h₀ := weight_nn he h n
    by_cases hy : small u s n
    · change _ ≤ d.weight s n * c + B * exc s d u n
      rw [exc,ite_eq_left hy,mul_comm B]
      exact (mul_le_mul_of_nonneg_left (hb n) h₀).trans
        (le_add_of_nonneg_left (mul_nonneg h₀ hc))
    change _ ≤ d.weight s n * c + B * exc s d u n
    rw [exc,ite_eq_right hy,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (hg n (not_lt.mp hy)) h₀
  rw [(ha.add h').tsum_eq,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.2 hB)

end

end Collatz.GapLaw
