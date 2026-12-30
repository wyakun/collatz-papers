module

public import CollatzRank.TotalHeight

/-! Logarithmic forms of the integer estimates, counting distinct states, and
the height sum along varying terminal times. -/

@[expose] public section
namespace CollatzRank
open Real Filter Topology
noncomputable section

theorem count_positive {u : ℕ → ℤ} {B : ℤ} {M : ℕ}
    (hp : ∀ j ≤ M, 0 < u j) (hb : ∀ j ≤ M, u j+1 ≤ B)
    (hd : Set.InjOn u (Set.Iic M)) : (M:ℤ)+2 ≤ B := by
  let f : Fin (M+1) → Fin (B.toNat-1) :=
    fun j => ⟨(u j.val).toNat - 1, by have := hp _ (Nat.le_of_lt_succ j.isLt)
                                      have := hb _ (Nat.le_of_lt_succ j.isLt)
                                      omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hi := hp _ (Nat.le_of_lt_succ i.isLt)
    have hj := hp _ (Nat.le_of_lt_succ j.isLt)
    have he := congrArg Fin.val hij
    dsimp [f] at he
    exact Fin.ext (hd (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) (by omega))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Fintype.card_fin] at h
  omega

variable {x : ℤ} {t : ℕ → ℕ} {b M : ℕ}

/-- Distinct observed values and distinct values throughout the full window
are separate hypotheses. -/
theorem sampled_lengths (hx : 0 < x) (h₀ : t 0 = 0)
    (hb : 1 ≤ b) (ht : ∀ i < M, t i + b ≤ t (i+1))
    (ho : ∀ i < M, oddCount x (t (i+1)) - oddCount x (t i) ≤ b) :
    let D := b*observedRank x t M
    (Set.InjOn (fun i => orbit x (t i)) (Set.Iic M) →
       logb 2 ((M:ℝ)+2) ≤ 3*logb 2 ((x:ℝ)+1)+19*D) ∧
    (Set.InjOn (orbit x) (Set.Iic (t M)) →
       logb 2 ((t M:ℝ)+2) ≤ 3*logb 2 ((x:ℝ)+1)+20*D) := by
  dsimp only
  constructor
  · intro hd
    have h := count_positive (fun _ _ => orbit_pos hx _) (sampled_peak hx h₀ hb ht ho) hd
    have e := log_of_peak hx (by positivity) h
    push_cast at e ⊢
    exact e
  · intro hd
    have h := count_positive (fun _ _ => orbit_pos hx _) (sampled_full_peak hx h₀ hb ht ho) hd
    have e := log_of_peak hx (by positivity) h
    push_cast at e ⊢
    exact e

theorem weighted_linear (hx : 0 < x) (N : ℕ) :
    totalHeight x N ≤ N * (logb 2 3 * logb 2 ((x:ℝ)+1) + 6 * logb 2 3 * minTableRank x N) := by
  apply (weighted_total_height hx N).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ (n : ℕ) : 2*(n:ℝ)+1 ≤ 3^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) (h₁ (minTableRank x N))
  rw [logb_pow] at h
  linarith

theorem weighted_subquadratic (hx : 0 < x) (N : ℕ → ℕ)
    (hl : Tendsto N atTop atTop)
    (hr : Tendsto (fun i => (minTableRank x (N i):ℝ) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => totalHeight x (N i) / (N i:ℝ)^2) atTop (𝓝 0) := by
  let C := logb 2 3 * logb 2 ((x:ℝ)+1)
  have hlim : Tendsto (fun i => C/(N i:ℝ) +
      (6*logb 2 3)*((minTableRank x (N i):ℝ) / N i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,add_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp hl).add (hr.const_mul (6*logb 2 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    exact div_nonneg (totalHeight_nonneg hx _) (sq_nonneg _)
  · intro k
    apply le_trans (div_le_div_of_nonneg_right (weighted_linear hx _) (sq_nonneg _))
    by_cases he : (N k:ℝ) = 0
    · simp [he]
    · unfold C
      apply le_of_eq
      field_simp

end
end CollatzRank
