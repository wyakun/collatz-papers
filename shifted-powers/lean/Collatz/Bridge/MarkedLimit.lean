module

public import Collatz.Bridge.EndLimit

/-!
# Passage to the limit in the marked-step recurrence
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Filter Rates
open scoped Topology

variable {I : Type*} {F : Filter I} {D : Line} {A : ℝ} {n : I → ℕ} {x : I → ℝ}

lemma front_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) (hl : ∀ i, D.Compatible (n i) (x i)) :
    Tendsto (fun i =>
      (∑ j ∈ range (front (n i)), rt (n i) * D.term j (n i-j) (x i)) -
      density D.q * D.U (x i)) F (𝓝 0) := by
  let f (i : I) (j : ℕ) := rt (n i) * D.term j (n i-j) (x i)
  let g (i : I) (j : ℕ) := density D.q * D.part (x i) j
  let C := localCost D.q A + density D.q * stripCost D.q A
  have h₀ := localCost_pos hD.1 ha
  have h₁ := density_pos hD.1
  have h₂ := strip_pos hD.1 ha
  have hc : 0 ≤ C := by unfold C; positivity
  have hb (i : I) (j : ℕ) (hj : j < front (n i)) : |f i j - g i j| ≤ C * decay j := by
    apply (abs_sub _ _).trans
    have hf : 0 ≤ f i j := mul_nonneg (rt_pos _).le (term_nonneg hD _ _ _)
    have hg : 0 ≤ g i j := mul_nonneg h₁.le (part_nonneg hD _ _)
    rw [abs_of_nonneg hf,abs_of_nonneg hg]
    unfold C
    rw [add_mul,mul_assoc (density D.q)]
    exact add_le_add (near_term hD ha (hx i) (front_short hj))
      (mul_le_mul_of_nonneg_left (part_le hD ha (hx i) j) h₁.le)
  have h₃ := compare_sums (front_grows.comp hn) f g hc hb (term_limit hD ha hn hx hl)
  have h₄ := (renewal_tail hD ha (front_grows.comp hn)
    (Eventually.of_forall hx)).const_mul (density D.q)
  rw [mul_zero] at h₄
  apply (small_sum h₃ h₄).congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply,f,g,← mul_sum,partialU]
  ring

lemma rear_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) :
    Tendsto (fun i => ∑ j ∈ range (rear (n i)), rt (n i) * D.term (n i-j) j (x i))
      F (𝓝 0) := by
  let f (i : I) (j : ℕ) := rt (n i) * D.term (n i-j) j (x i)
  have hb (i : I) (j : ℕ) (hj : j < rear (n i)) :
      |f i j - 0| ≤ localCost D.q A * decay j := by
    rw [sub_zero,abs_of_nonneg (show 0 ≤ f i j from
      mul_nonneg (rt_pos _).le (term_nonneg hD _ _ _))]
    exact far_majorant hD ha (hx i) (rear_short hj)
  have ht := compare_sums (rear_grows.comp hn) f (fun _ _ => 0)
    (localCost_pos hD.1 ha).le hb
    (fun j => by simpa only [sub_zero] using other_limit hD ha hn hx j)
  simpa only [Function.comp_apply,f,sum_const_zero,sub_zero] using ht

theorem marked_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) (hl : ∀ i, D.Compatible (n i) (x i)) :
    Tendsto (fun i => rt (n i) * ((n i:ℝ) * D.Q D.q (n i) (x i)) -
      density D.q * D.U (x i)) F (𝓝 0) := by
  apply (small_sum (front_limit hD ha hn hx hl) (rear_limit hD ha hn hx)).congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [recurrence,mul_sum,split_range]
  have he : ∑ j ∈ range (rear (n i)), rt (n i) * D.term (n i-j) (n i-(n i-j)) (x i) =
      ∑ j ∈ range (rear (n i)), rt (n i) * D.term (n i-j) j (x i) := by
    apply sum_congr rfl
    intro j hj
    have := rear_short (mem_range.mp hj)
    rw [Nat.sub_sub_self (by omega)]
  rw [he]
  ring

end Collatz.Bridge.Line
