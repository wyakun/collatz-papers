module

public import Collatz.Bridge.PieceBounds

/-!
# Approximation at one end using a truncated renewal function
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Rates Finset Filter
open scoped Topology

variable {I : Type*} {F : Filter I} {D : Line} {A : ℝ} {n k : I → ℕ} {a b : I → ℝ}

lemma piece_limit_aux (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hk : Tendsto k F atTop) (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A)
    (hc : ∀ i, D.Compatible (n i) (a i-b i)) (j : ℕ) :
    Tendsto (fun i => rt (n i-j)^3 * D.endPiece D.q j (n i-j) (a i) (b i) -
      density D.q * D.lead (k i) j (a i) (b i)) F (𝓝 0) := by
  let f (i : I) (u : ℝ) := rt (n i-j)^3 * D.flip.Q D.q (n i-j) (b i-a i+u)
  let g (i : I) (u : ℝ) := density D.q * D.flip.partialU (k i) (b i-a i+u)
  have hd := density_pos hD.1
  have ht := ((tendsto_sum_nat_add decay).comp hk).const_mul
    (density D.q * stripCost D.q A)
  rw [mul_zero] at ht
  have hs (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in F, ∀ u ∈ D.strip j (a i), |f i u - g i u| ≤ ε := by
    have hh : 0 < ε/2 := by positivity
    filter_upwards [hn.eventually (eventually_ge_atTop j),
      ((sub_grows j).comp hn).eventually (positive_rt hD.flip ha hh),
      ht.eventually_lt_const hh] with i hi hf hg u hu
    obtain ⟨hu₁,_,hu₂⟩ := mem_strip.mp hu
    have h₃ := ((hc i).sub (level_compatible hu₁) hi).neg
    rw [show -(a i-b i-u)=b i-a i+u by ring] at h₃
    have hy : b i-a i+u ≤ A := by linarith [h₂ i]
    have hl : |f i u - density D.q * D.flip.U (b i-a i+u)| < ε/2 := hf _ hy h₃
    have hr : |density D.q * D.flip.U (b i-a i+u) - g i u| ≤ ε/2 := by
      unfold g
      rw [← mul_sub,abs_mul,abs_of_pos hd,abs_sub_comm]
      apply le_trans (mul_le_mul_of_nonneg_left (partial_error hD.flip ha hy _) hd.le)
      rw [← mul_assoc]
      exact hg.le
    apply (abs_sub_le _ (density D.q * D.flip.U (b i-a i+u)) _).trans
    linarith
  apply (strip_tests hD ha h₁ j f g hs).congr'
  apply Eventually.of_forall
  intro i
  simp only [f,g,endPiece,lead,strip,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma piece_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hk : Tendsto k F atTop) (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A)
    (hc : ∀ i, D.Compatible (n i) (a i-b i)) (j : ℕ) :
    Tendsto (fun i => rt (n i)^3 * D.endPiece D.q j (n i-j) (a i) (b i) -
      density D.q * D.lead (k i) j (a i) (b i)) F (𝓝 0) := by
  have hd := density_pos hD.1
  have hb : ∀ᶠ i in F, |density D.q * D.lead (k i) j (a i) (b i)| ≤
      density D.q * (stripCost D.q A * totalCost D.q A * decay j) := by
    apply Eventually.of_forall
    intro i
    rw [abs_of_nonneg (mul_nonneg hd.le (lead_nonneg hD _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (lead_bound hD ha (h₁ i) (h₂ i) _ _) hd.le
  have hr := ((rt_ratio j).comp hn).pow 3
  rw [one_pow] at hr
  apply (moving_scale hr (piece_limit_aux hD ha hn hk h₁ h₂ hc j) hb).congr'
  apply Eventually.of_forall
  intro i
  dsimp
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos (rt_pos _) _).ne',one_mul]

lemma end_sum {l : I → ℕ} (hD : D.Regular) (ha : 0 ≤ A)
    (hn : Tendsto n F atTop) (hk : Tendsto k F atTop) (hl : Tendsto l F atTop)
    (hcut : ∀ i j, j < l i → 2*j ≤ n i) (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A)
    (hc : ∀ i, D.Compatible (n i) (a i-b i)) :
    Tendsto (fun i => (∑ j ∈ range (l i),
      rt (n i)^3 * D.endPiece D.q j (n i-j) (a i) (b i)) -
      ∑ j ∈ range (l i), density D.q * D.lead (k i) j (a i) (b i)) F (𝓝 0) := by
  have h₃ := strip_pos hD.1 ha
  have h₄ := cost_pos hD.1 ha
  have h₅ := density_pos hD.1
  have h₆ := total_nonneg hD.1 ha
  let C := stripCost D.q A * (8*ballotCost D.q A) +
    density D.q * (stripCost D.q A * totalCost D.q A)
  have hC : 0 ≤ C := by unfold C; positivity
  apply compare_sums hl _ _ hC _ (piece_limit hD ha hn hk h₁ h₂ hc)
  intro i j hj
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (rt_pos _).le _) (end_nonneg hD _ _ _ _)),
    abs_of_nonneg (mul_nonneg h₅.le (lead_nonneg hD _ _ _ _))]
  unfold C
  rw [add_mul,mul_assoc (density D.q)]
  exact add_le_add (end_bound hD ha (h₁ i) (h₂ i) (hcut i j hj))
    (mul_le_mul_of_nonneg_left (lead_bound hD ha (h₁ i) (h₂ i) _ _) h₅.le)

end Collatz.Bridge.Line
