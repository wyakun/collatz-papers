module

public import Collatz.Bridge.PieceLimit

/-!
# Combining the two strict parts of a bridge
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Filter Rates
open scoped Topology

lemma two_ends (D : Line) (n : ℕ) (a b : ℝ) :
    D.kernel D.q n a b =
    (∑ j ∈ range (front n), D.flip.endPiece D.q j (n-j) a b) +
    (∑ l ∈ range (rear n), D.endPiece D.q l (n-l) b a) := by
  have h : D.kernel D.q n a b = ∑ j ∈ range (n+1), D.piece D.q j (n-j) a b := by
    rw [split_kernel,← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.add_sub_cancel,Nat.sub_sub_self (by omega)]
  rw [h,split_range]
  congr 1
  · exact sum_congr rfl fun _ _ => piece_left _ _ _ _ _ _
  · apply sum_congr rfl
    intro l hl
    have := rear_short (mem_range.mp hl)
    rw [Nat.sub_sub_self (by omega),piece_right]

variable {I : Type*} {F : Filter I} {D : Line} {A : ℝ} {n : I → ℕ} {a b : I → ℝ}

theorem truncated_bridge (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A) (hc : ∀ i, D.Compatible (n i) (b i-a i)) :
    Tendsto (fun i => rt (n i)^3 * D.kernel D.q (n i) (a i) (b i) -
      density D.q * (D.flip.partialU (front (n i)) (a i) * D.partialU (rear (n i)) (b i)))
      F (𝓝 0) := by
  have hc' (i : I) : D.flip.Compatible (n i) (a i-b i) := by
    rw [← neg_sub (b i)]
    exact (hc i).neg
  have hL := end_sum hD.flip ha hn (rear_grows.comp hn) (front_grows.comp hn)
    (fun _ _ h => front_short h) h₁ h₂ hc'
  have hR := end_sum hD ha hn (front_grows.comp hn) (rear_grows.comp hn)
    (fun _ _ h => rear_short h) h₂ h₁ hc
  apply (small_sum hL hR).congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply,← mul_sum]
  rw [two_ends,← product_partition hD (hc i)]
  simp only [show D.flip.q = D.q by rfl]
  ring

lemma product_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A) :
    Tendsto (fun i => D.flip.partialU (front (n i)) (a i) * D.partialU (rear (n i)) (b i) -
        D.flip.U (a i) * D.U (b i)) F (𝓝 0) := by
  have hl := renewal_tail hD.flip ha (front_grows.comp hn) (Eventually.of_forall h₁)
  have hr := renewal_tail hD ha (rear_grows.comp hn) (Eventually.of_forall h₂)
  have hv : ∀ᶠ i in F, |D.partialU (rear (n i)) (b i)| ≤ totalCost D.q A :=
    Eventually.of_forall fun i => by
      rw [abs_of_nonneg (partial_nonneg hD _ _)]
      exact partial_bound hD ha (h₂ i) _
  have hw : ∀ᶠ i in F, |D.flip.U (a i)| ≤ totalCost D.q A := Eventually.of_forall fun i => by
    rw [abs_of_nonneg (U_nonneg hD.flip _)]
    exact U_bound hD.flip ha (h₁ i)
  apply (small_sum (mul_bounded hl hv) (mul_bounded hr hw)).congr'
  exact Eventually.of_forall fun _ => by dsimp; ring

theorem bridge_rt (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A) (hc : ∀ i, D.Compatible (n i) (b i-a i)) :
    Tendsto (fun i => rt (n i)^3 * D.kernel D.q (n i) (a i) (b i) -
      density D.q * D.flip.U (a i) * D.U (b i)) F (𝓝 0) := by
  have hl := truncated_bridge hD ha hn h₁ h₂ hc
  have hr := (product_limit hD ha hn h₁ h₂).const_mul (density D.q)
  rw [mul_zero] at hr
  apply (small_sum hl hr).congr'
  exact Eventually.of_forall fun _ => by dsimp; ring

end Collatz.Bridge.Line
