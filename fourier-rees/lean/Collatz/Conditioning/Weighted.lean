module

public import Collatz.Conditioning.Predict
public import Collatz.Moment.Both

/-!
# Choosing the white penalty and combining two exponential estimates
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p β γ a : ℝ}

theorem gate_le (hb : β ≤ 2*p*(1-p)*(1-Real.exp (-2*γ))) : gate p β γ ≤ 1 := by
  have he : 1-2*p*(1-p)*(1-Real.exp (-2*γ)) ≤ Real.exp (-β) := by
    linarith [Real.add_one_le_exp (-β)]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos β).le).trans_eq
    (by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])

lemma factor_pos (hγ : 0 < γ) : 0 < 1-Real.exp (-2*γ) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

lemma gate_compact (hγ : 0 < γ) (ha : 0 < a) (hl : a ≤ p) (hu : p ≤ 1-a) :
    gate p (2*a*a*(1-Real.exp (-2*γ))) γ ≤ 1 := by
  apply gate_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hl (by norm_num)) (by linarith)
    ha.le (by linarith)) (factor_pos hγ).le

lemma gate_sparse (hγ : 0 < γ) (hp : 0 < p) (hu : p ≤ 1/2)
    (hb : β ≤ 1-Real.exp (-2*γ)) :
    gate p (β*p) γ ≤ 1 := by
  apply gate_le
  rw [mul_comm β]
  exact mul_le_mul_of_nonneg_left hb hp.le |>.trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (factor_pos hγ).le)

lemma tilted_mean {l : ℕ} {w t : Bits l → ℕ} (c : Bits l → ℝ)
    (h : Predictable w t) (hp : Bias p) (hg : gate p β γ ≤ 1)
    {C : ℝ} (hc : E p (fun i => Real.exp (-β*w i+c i)) ≤ C) :
    E p (fun i => Real.exp (-γ*t i + c i/2)) ≤ (1+C)/2 := by
  have he := h.estimate hp hg
  let f := fun i => tilted β γ (w i) (t i)
  let g := fun i => Real.exp (-β*w i+c i)
  trans E p (fun i => (1/2)*(f i+g i))
  · apply E_mono hp
    intro i
    unfold f g tilted
    rw [one_div,inv_mul_eq_div,
      show -γ*t i + c i/2 = (β*w i - 2*γ*t i+(-β*w i+c i))/2 by ring]
    exact Moment.pair_average _ _
  rw [E_mul,E_add]
  unfold f g
  linarith

/-- Lemma 6.3 with the same cost J in both inequalities. No admissibility
condition or predictability of J is required. -/
theorem predictable_pairs {l : ℕ} {w t : Bits l → ℕ} (J : Bits l → ℝ)
    (h : Predictable w t) (hp : Bias p)
    (hb : β ≤ 2*p*(1-p)*(1-Real.exp (-2*γ))) :
    E p (fun i => Real.exp (β*w i - 2*γ*t i)) ≤ 1 ∧
    ∀ C : ℝ, E p (fun i => Real.exp (-β*w i + 2*J i)) ≤ C →
      E p (fun i => Real.exp (-γ*t i + J i)) ≤ (1+C)/2 := by
  refine ⟨h.estimate hp (gate_le hb), ?_⟩
  intro C hc
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
    tilted_mean (fun i => 2*J i) h hp (gate_le hb) hc

end

end Collatz.Conditioning
