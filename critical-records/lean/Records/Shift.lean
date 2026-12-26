module

public import Records.Kernel

/-! A strict convolution inequality with a shifted summable weight. The saving is uniform in the initial intercept. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open scoped Topology
open Collatz.Bridge (decay decay_pos decay_sum)
variable {a g C L R h u v : ℝ} {n j M r : ℕ}

lemma right_choice {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousAt f b) (hc : f b < 1) :
    ∃ x : ℝ, b < x ∧ f x < 1 := by
  have ht : Tendsto f (𝓝[>] b) (𝓝 (f b)) := hf.continuousWithinAt
  exact ((show ∀ᶠ x in 𝓝[>] b, b < x from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hc)).exists

lemma decay_ratio {i k : ℕ} (h : rt i ≤ u * rt k) :
    decay k ≤ u^3 * decay i := by
  rw [decay,decay,← div_eq_mul_one_div,div_le_div_iff₀ (pow_pos (rt_pos _) _) (pow_pos (rt_pos _) _)]
  simpa [mul_pow] using pow_le_pow_left₀ (rt_pos i).le h 3

lemma choose_ratio (hu : 1 < u) :
    ∃ v : ℝ, 0 < v ∧ ∀ M n j : ℕ, j ≤ n →
      decay (n-j+M) ≤ u^3*decay (n+M) ∨ decay j ≤ v^3*decay (n+M) := by
  have h : 1 < u^2 := by nlinarith
  let v := u^2 / (u^2-1)
  have hv : 1 ≤ v := (le_div_iff₀ (by linarith : 0 < u^2-1)).mpr (by linarith)
  refine ⟨v,lt_of_lt_of_le one_pos hv,?_⟩
  intro M n j hj
  by_cases hp : rt (n+M) ≤ u * rt (n-j+M)
  · exact .inl (decay_ratio hp)
  right
  apply decay_ratio
  have hu' : 0 < u := by linarith
  have hb := pow_le_pow_left₀ (mul_pos hu' (rt_pos _)).le (le_of_not_ge hp) 2
  rw [mul_pow,rt_sq,rt_sq] at hb
  push_cast [Nat.cast_sub hj] at hb
  have hk : (n:ℝ)+M+1 ≤ v * ((j:ℝ)+1) := by
    unfold v
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < u^2-1)]
    linarith only [hb,h]
  have hw := mul_le_mul_of_nonneg_right (show v ≤ v^2 by nlinarith) (by positivity : (0:ℝ) ≤ j+1)
  have he : rt (n+M)^2 ≤ (v*rt j)^2 := by
    rw [mul_pow,rt_sq,rt_sq,Nat.cast_add]
    exact hk.trans hw
  nlinarith [mul_nonneg (zero_le_one.trans hv) (rt_pos j).le, rt_pos (n+M)]

lemma tail_decay (n M : ℕ) :
    ∑ j ∈ range (n+1), decay (n-j+M) ≤ ∑' j, decay (j+M) := by
  have hs := (summable_nat_add_iff M).mpr decay_sum
  have ht := hs.sum_le_tsum (range (n+1)) (fun i _ => (decay_pos _).le)
  rw [← sum_range_reflect] at ht
  simpa only [Nat.add_sub_cancel] using ht

theorem shift_weight (hg : Bias g) (hc : 0 < C) :
    ∃ M : ℕ, ∃ δ : ℝ, Bias δ ∧ ∀ (n : ℕ) (P : ℝ) (T : ℕ → ℝ), 0 ≤ P →
      (∀ j, 0 ≤ T j) → (∑ j ∈ range (n+1), T j ≤ g * P) →
      (∀ j, T j ≤ C * decay j * P) →
      ∑ j ∈ range (n+1), T j * decay (n-j+M) ≤ δ * P * decay (n+M) := by
  obtain ⟨u,hu,ht⟩ := right_choice (f := fun x : ℝ => g*x^3) (b := 1)
    (by fun_prop) (by simpa using hg.2)
  obtain ⟨v,hv,hv'⟩ := choose_ratio hu
  let δ := (1+g*u^3)/2
  have hu' : 0 < u := by linarith
  have hδ : Bias δ := by
    have := hg.1
    exact ⟨by unfold δ; positivity,by unfold δ; linarith⟩
  have ht' := (tendsto_sum_nat_add decay).const_mul (C*v^3)
  rw [mul_zero] at ht'
  obtain ⟨M,hm⟩ := (ht'.eventually_lt_const (by unfold δ; linarith : 0 < δ-g*u^3)).exists
  refine ⟨M,δ,hδ,?_⟩
  intro n P T hp h₀ h₁ h₂
  have hn := decay_pos (n+M)
  have hj (j : ℕ) (hj : j ∈ range (n+1)) :
      T j * decay (n-j+M) ≤
      T j * (u^3*decay (n+M)) + (C*v^3*P*decay (n+M)) * decay (n-j+M) := by
    have ha := h₀ j
    have hb := decay_pos (n-j+M)
    rcases hv' M n j (Nat.le_of_lt_succ (mem_range.mp hj)) with hx|hx
    · exact (mul_le_mul_of_nonneg_left hx ha).trans (le_add_of_nonneg_right (by positivity))
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right _ hb.le
    apply (h₂ j).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) hp).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum hj).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_left (tail_decay n M) (by positivity))).trans
  have hs : C*v^3*(∑' j, decay (j+M)) ≤ δ-g*u^3 := hm.le
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hp hn.le)]

end
end Collatz.B2
