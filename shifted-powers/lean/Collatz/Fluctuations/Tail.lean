module

public import Collatz.Fluctuations.Lengths

/-!
# Tail control on sets of grid points
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

variable {q : ℝ} {d : ℕ} {z : ℕ → ℕ}

theorem grid_sum (hq : Bias q) (hl : q < slope) (hd : 0 < d) :
    ∀ᶠ t in atTop, Summable (massGrid q d t) := by
  filter_upwards [(fine hq hl hd).grows.eventually (eventually_ge_atTop 1)] with t ht
  exact gaussian_sum ht _

lemma grid_nn (hq : Bias q) (d t k : ℕ) : 0 ≤ massGrid q d t k :=
  div_nonneg (phi_pos _).le
    (div_nonneg (mul_nonneg (spread_pos hq).le (sqrt_nonneg _)) (Nat.cast_nonneg d))

theorem grid_total (hq : Bias q) (hl : q < slope) (hd : 0 < d) :
    Tendsto (fun t => ∑' k, massGrid q d t k) atTop (𝓝 1) :=
  (fine hq hl hd).total

def outside (q : ℝ) (d : ℕ) (r : ℕ → ℝ) (t k : ℕ) :=
  r t < |node (center q*t/d) (spread q*√t/d) k|

open Classical in
theorem grid_tail (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun t => ∑' k, if outside q d r t k then massGrid q d t k else 0)
      atTop (𝓝 0) := by
  refine ((fine hq hl hd).tail hr).congr' (Eventually.of_forall fun t => ?_)
  apply tsum_congr
  intro k
  unfold outside massGrid
  split_ifs <;> rfl

open Classical in
theorem tail_transfer {f g : ℕ → ℕ → ℝ}
    (hf : ∀ᶠ t in atTop, Summable (f t)) (hg : ∀ᶠ t in atTop, Summable (g t))
    (hf' : ∀ᶠ t in atTop, ∀ k, 0 ≤ f t k) (hg' : ∀ᶠ t in atTop, ∀ k, 0 ≤ g t k)
    (he : Tendsto (fun t => ∑' k, |f t k-g t k|) atTop (𝓝 0))
    (P : ℕ → ℕ → Prop)
    (ht : Tendsto (fun t => ∑' k, if P t k then g t k else 0) atTop (𝓝 0)) :
    Tendsto (fun t => ∑' k, if P t k then f t k else 0) atTop (𝓝 0) := by
  have hb := he.add ht
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [hf'] with t h
    exact tsum_nonneg fun k => by split <;> simp [h k]
  filter_upwards [hf,hg,hf',hg'] with t h₁ h₂ h₃ h₄
  have h' : Summable (fun k => if P t k then f t k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split <;> simp [h₃ k])
      (fun k => by split <;> simp [h₃ k]) h₁
  have h'' : Summable (fun k => if P t k then g t k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split <;> simp [h₄ k])
      (fun k => by split <;> simp [h₄ k]) h₂
  rw [← (h₁.sub h₂).abs.tsum_add h'']
  apply h'.tsum_le_tsum _ ((h₁.sub h₂).abs.add h'')
  intro k
  split <;> linarith [le_abs_self (f t k-g t k),abs_nonneg (f t k-g t k)]

end

end Collatz.Fluctuations
