module

public import Collatz.Digits.Pair

/-!
# The multiplicative cost of the tests seen so far
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

open Classical

variable (δ : ℝ) (u : ℕ) (b : ℕ → ℕ)

def hits (k j : ℕ) :=
  ∑ i ∈ range k, if success δ (query u (b i) i j) then (1:ℕ) else 0

def weight (k j : ℕ) := (1/2:ℝ) ^ hits δ u b k j

theorem hit_step (k j : ℕ) :
    hits δ u b (k+1) j = hits δ u b k j +
      if success δ (query u (b k) k j) then 1 else 0 := sum_range_succ _ _

lemma weight_step (k j : ℕ) :
    weight δ u b (k+1) j = weight δ u b k j *
      if success δ (query u (b k) k j) then 1/2 else 1 := by
  unfold weight
  rw [hit_step,pow_add]
  split <;> simp

lemma weight_nonneg (k j : ℕ) : 0 ≤ weight δ u b k j := by unfold weight; positivity

lemma weight_le (k j : ℕ) : weight δ u b k j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma hits_period {i k : ℕ} (hi : i ≤ k+1) (j : ℕ) :
    hits δ u b i (j+4^(k+1)) = hits δ u b i j := by
  refine sum_congr rfl (fun s hs => ?_)
  rw [mem_range] at hs
  obtain ⟨z,hz⟩ := query_period u (b s) j (show s ≤ k by omega)
  simp only [hz,translated]

lemma lower_weights {e i : ℕ} (he : e ≤ 1) (hi : 2 ≤ i) (hu : Odd u) (j : ℕ) :
    weight δ (2^e*u) b i (j+offset e i) = weight δ (2^e*u) b i j := by
  unfold weight
  congr 1
  refine sum_congr rfl (fun s hs => ?_)
  obtain ⟨z,hz⟩ := lower_queries he hi hu (b s) j (mem_range.mp hs)
  simp only [hz,translated]

end

end Collatz.Digits
