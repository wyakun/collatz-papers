module

public import Collatz.Bridge.MarkedLimit

/-!
# Uniform one-ended local limit

The value at a nonpositive height is automatically zero once
the length is positive. Both normalizations are included.
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Filter Rates
open scoped Topology

lemma uniformize {X : Type*} (P : ℕ → X → Prop) (f : ℕ → X → ℝ)
    (h : ∀ (n : ℕ → ℕ) (x : ℕ → X), Tendsto n atTop atTop →
      (∀ i, P (n i) (x i)) → Tendsto (fun i => f (n i) (x i)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, P n x → |f n x| < ε := by
  by_contra ht
  rw [eventually_atTop] at ht
  push Not at ht
  choose n hn x hx hb using ht
  have hf := h n x (tendsto_atTop_mono hn tendsto_id) hx
  obtain ⟨i,hi⟩ := ((Metric.tendsto_nhds.mp hf) ε he).exists
  rw [Real.dist_eq,sub_zero] at hi
  exact not_lt.mpr (hb i) hi

lemma normalization : Tendsto (fun n : ℕ => Real.sqrt n / rt n) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := 1))
  have hs := ((tendsto_const_nhds (x := 1)).sub (h.const_div_atTop 1)).sqrt
  rw [sub_zero,Real.sqrt_one] at hs
  apply hs.congr'
  apply Eventually.of_forall
  intro n
  dsimp
  rw [rt,← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

variable {I : Type*} {F : Filter I} {n : I → ℕ}

lemma replace_scale {f g : I → ℝ} {C : ℝ} (hn : Tendsto n F atTop)
    (h : Tendsto (fun i => rt (n i)^3 * f i - g i) F (𝓝 0))
    (hg : ∀ i, |g i| ≤ C) :
    Tendsto (fun i => Real.sqrt (n i)^3 * f i - g i) F (𝓝 0) := by
  have hs := (normalization.comp hn).pow 3
  rw [one_pow] at hs
  apply (moving_scale hs h (Eventually.of_forall hg)).congr'
  apply Eventually.of_forall
  intro i
  dsimp
  rw [one_mul,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos (rt_pos _) _).ne']

namespace Line

variable {D : Line} {A ε : ℝ} {x : I → ℝ}

lemma U_control (hD : D.Regular) (ha : 0 ≤ A) {y : ℝ} (hy : y ≤ A) :
    |density D.q * D.U y| ≤ density D.q * totalCost D.q A := by
  have hc := (density_pos hD.1).le
  rw [abs_of_nonneg (mul_nonneg hc (U_nonneg hD _))]
  exact mul_le_mul_of_nonneg_left (U_bound hD ha hy) hc

lemma positive_seq (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) (hl : ∀ i, D.Compatible (n i) (x i)) :
    Tendsto (fun i => rt (n i)^3 * D.Q D.q (n i) (x i) - density D.q * D.U (x i))
      F (𝓝 0) := by
  have ht := ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hn).const_div_atTop 1
  have hs := ht.const_add 1
  rw [add_zero] at hs
  apply (moving_scale hs (marked_limit hD ha hn hx hl)
    (Eventually.of_forall fun i => U_control hD ha (hx i))).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [one_mul,pow_succ,rt_sq]
  field_simp

theorem positive_rt (hD : D.Regular) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, x ≤ A → D.Compatible n x →
      |rt n^3 * D.Q D.q n x - density D.q * D.U x| < ε := by
  simp only [← and_imp]
  apply uniformize _ _ _ he
  intro n x hn hx
  exact positive_seq hD ha hn (fun i => (hx i).1) (fun i => (hx i).2)

theorem positive (hD : D.Regular) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, x ≤ A → D.Compatible n x →
      |Real.sqrt n^3 * D.Q D.q n x - density D.q * D.U x| < ε := by
  simp only [← and_imp]
  apply uniformize _ _ _ he
  intro n x hn hx
  exact replace_scale hn (positive_seq hD ha hn (fun i => (hx i).1) (fun i => (hx i).2))
    (fun i => U_control hD ha (hx i).1)

end Line

end Collatz.Bridge
