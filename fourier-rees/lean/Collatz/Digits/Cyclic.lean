module

public import Collatz.Digits.Weight

/-!
# Contraction by three quarters under a cyclic average
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {δ : ℝ} {e i u : ℕ} (b : ℕ → ℕ)

theorem paired (hd : δ < 1/8) (he : e ≤ 1) (hi : 2 ≤ i) (hu : Odd u) (j : ℕ) :
    weight δ (2^e*u) b (i+1) j + weight δ (2^e*u) b (i+1) (j+offset e i) ≤
      3/2 * weight δ (2^e*u) b i j := by
  obtain ⟨z,hz⟩ := upper_query he hi hu (b i) j
  rw [weight_step,weight_step]
  rw [lower_weights δ u b he hi hu j]
  have hg : success δ (query (2^e*u) (b i) i j) ∨
      success δ (query (2^e*u) (b i) i (j+offset e i)) := by
    rw [hz,translated]
    exact either_side hd _
  have hw := weight_nonneg δ (2^e*u) b i j
  split <;> split <;> first | linarith | tauto

lemma translate_sum {T : ℕ} {f : ℕ → ℝ} (h : ∀ j, f (j+T) = f j) (s : ℕ) :
    ∑ j ∈ range T, f (s+j) = ∑ j ∈ range T, f j := by
  have e := congrArg (fun t => ∑ j ∈ range t, f j) (Nat.add_comm s T)
  simp only [sum_range_add,show (fun j => f (T+j))=f by
    funext j; rw [Nat.add_comm,h]] at e
  linarith

lemma translate_right {T : ℕ} {f : ℕ → ℝ} (h : ∀ j, f (j+T) = f j) (s : ℕ) :
    ∑ j ∈ range T, f (j+s) = ∑ j ∈ range T, f j := by
  simpa only [Nat.add_comm _ s] using translate_sum h s

theorem one_step (hd : δ < 1/8) (he : e ≤ 1) (hi : 2 ≤ i) (hu : Odd u)
    {k : ℕ} (hk : i ≤ k) :
    ∑ j ∈ range (4^(k+1)), weight δ (2^e*u) b (i+1) j ≤
      3/4 * ∑ j ∈ range (4^(k+1)), weight δ (2^e*u) b i j := by
  have hper : ∀ j, weight δ (2^e*u) b (i+1) (j+4^(k+1)) = weight δ (2^e*u) b (i+1) j :=
    fun j => by rw [weight, hits_period _ _ _ (Nat.succ_le_succ hk),← weight]
  have h := sum_le_sum (s := range (4^(k+1))) (fun j _ => paired b hd he hi hu j)
  rw [sum_add_distrib,translate_right hper,← mul_sum] at h
  linarith

end

end Collatz.Digits
