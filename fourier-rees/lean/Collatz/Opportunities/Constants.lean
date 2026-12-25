module

public import Collatz.Opportunities.Witness

/-!
# Rates independent of the sparsity of the free word
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Precision

def rebate (γ : ℝ) := (1-exp (-(2*γ)))/2

structure Budget (r γ d c : ℝ) : Prop where
  rad : 0 < r
  small : r ≤ 1/4
  pos : 0 < γ
  drift : 0 < d
  upper : d ≤ 1/16
  pays : 16*d ≤ rebate γ * floorMass r
  gain : 0 < c
  scale : 128*c ≤ d*δ

variable {r γ d c p : ℝ}

lemma rebate_pos (hg : 0 < γ) : 0 < rebate γ := by
  have hh : exp (-(2*γ)) < 1 := exp_lt_one_iff.mpr (by linarith)
  exact half_pos (sub_pos.mpr hh)

theorem choose_budget (hr : 0 < r) (hr' : r ≤ 1/4) (hg : 0 < γ) :
    ∃ d c, Budget r γ d c := by
  let d := min (1/16) (rebate γ * floorMass r / 16)
  have hm : 0 < floorMass r := by unfold floorMass; positivity
  have hd : 0 < d := lt_min (by norm_num) (by have := rebate_pos hg; positivity)
  refine ⟨d,d*δ/128,hr,hr',hg,hd,min_le_left _ _,?_,?_,?_⟩
  · linarith only [show d ≤ rebate γ * floorMass r / 16 from min_le_right _ _]
  · have := δ_pos
    positivity
  · linarith

lemma Budget.c_le_d (h : Budget r γ d c) : c ≤ d := by
  linarith only [h.scale,h.drift,mul_lt_mul_of_pos_left δ_lt h.drift]

lemma Budget.c_small (h : Budget r γ d c) : c ≤ 1/5 := by
  linarith only [h.c_le_d,h.upper]

def slopeAt (d p : ℝ) := if p ≤ 1/4 then d*p else 0

lemma Budget.bounded (h : Budget r γ d c) (hp : Bias p) :
    0 ≤ slopeAt d p ∧ slopeAt d p ≤ 1/16 := by
  unfold slopeAt
  split
  · exact ⟨mul_nonneg h.drift.le hp.1.le,
      (mul_le_of_le_one_right h.drift.le hp.2.le).trans h.upper⟩
  norm_num

lemma exp_upper {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/5) : exp z ≤ 1 + 5*z/4 := by
  rw [← neg_neg z,exp_neg]
  apply (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-z))
    (by linarith : 0 ≤ 1 + 5 * - -z /4)
  nlinarith only [he,hz,hu,mul_le_mul_of_nonneg_right hu hz]

lemma exp_lower {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/5) : exp (-z) ≤ 1 - 3*z/4 := by
  rw [exp_neg]
  apply (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp z)
    (by linarith : 0 ≤ 1 - 3*z/4)
  nlinarith only [he,hz,hu,mul_le_mul_of_nonneg_right hu hz]

end

end Collatz.Opportunities
