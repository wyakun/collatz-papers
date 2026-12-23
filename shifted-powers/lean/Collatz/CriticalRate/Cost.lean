module

public import Collatz.CriticalRate.Choice

/-!
# Minimizing the cost of the critical prefix and a fair suffix
-/

@[expose] public section

namespace Collatz.CriticalRate

open Rates Set Real

noncomputable section

variable {β κ q x : ℝ}

def required (β x : ℝ) := (slope-x*β)/(1-x)

def costAt (β κ x : ℝ) :=
  if x = 1 then κ else x*κ + (1-x)*upperCost (required β x)

def values (β κ : ℝ) := costAt β κ '' Icc 0 1

lemma at_zero (β κ : ℝ) : costAt β κ 0 = rate 2 := by
  simp only [costAt,zero_ne_one,ite_false,zero_mul,sub_zero,one_mul,zero_add,required,div_one,
    upper_eq tilt_slope.1]
  rw [← J_square,J_score tilt_slope]

lemma at_one (β κ : ℝ) : costAt β κ 1 = κ := by simp [costAt]

lemma required_le (hb : slope ≤ β) (hx : x ∈ Ico (0:ℝ) 1) :
    required β x ≤ slope := by
  rw [required,div_le_iff₀ (sub_pos.mpr hx.2)]
  linarith only [mul_le_mul_of_nonneg_left hb hx.1]

lemma split_score (β q : ℝ) (hx : x < 1) :
    x*score β q + (1-x)*score (required β x) q = score slope q := by
  have hd : 0 < 1-x := sub_pos.mpr hx
  unfold required score
  field_simp
  ring

theorem lower_bound (hb : slope ≤ β) (hq : q ∈ Icc (1/2:ℝ) slope)
    (hk : score β q ≤ κ) (hx : x ∈ Icc (0:ℝ) 1) :
    score slope q ≤ costAt β κ x := by
  rcases hx.2.eq_or_lt with h|h
  · rw [h,at_one]
    apply le_trans _ hk
    rw [shift (bounded_bias hq) β slope]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hb)
      (odds_nonneg (bounded_bias hq) hq.1))
  rw [costAt,ite_eq_right h.ne,← split_score β q h]
  exact add_le_add (mul_le_mul_of_nonneg_left hk hx.1)
    (mul_le_mul_of_nonneg_left (support hq (required_le hb ⟨hx.1,h⟩))
      (sub_pos.mpr h).le)

def share (β q : ℝ) := (slope-q)/(β-q)

lemma share_range (hb : slope ≤ β) (hq : q < slope) :
    share β q ∈ Ioc (0:ℝ) 1 := by
  have hp := sub_pos.mpr (hq.trans_le hb)
  exact ⟨div_pos (sub_pos.mpr hq) hp,(div_le_one hp).mpr (by linarith only [hb])⟩

theorem optimal_share (hb : slope ≤ β) (hq : q ∈ Ioo (1/2:ℝ) slope)
    (hk : score β q = κ) :
    costAt β κ (share β q) = score slope q := by
  rcases hb.eq_or_lt with h|h
  · subst β
    rw [share,div_self (sub_pos.mpr hq.2).ne',at_one,hk]
  have hq' := sub_pos.mpr (hq.2.trans h)
  have hx : share β q < 1 := (div_lt_one hq').mpr (by linarith only [h])
  have he : required β (share β q) = q := by
    rw [required,div_eq_iff (sub_pos.mpr hx).ne',share]
    field_simp
    ring
  rw [costAt,ite_eq_right hx.ne,← hk,← split_score β q hx,he,upper_eq hq.1]

end

end Collatz.CriticalRate
