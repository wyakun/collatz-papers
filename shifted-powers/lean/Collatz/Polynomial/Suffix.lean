module

public import Collatz.Polynomial.Fixed

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {n L w t : ℕ} {q δ : ℝ}

def NearCount (q δ : ℝ) (u : Bits L) := |dev q u| ≤ L*δ

lemma near_count (hq : Bias q) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, (1/2:ℝ) ≤ prob (n := L) q (NearCount q δ) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4/δ^2))
  filter_upwards [ht,eventually_gt_atTop 0] with L hL hn
  have hi : ∀ u : Bits L, (L:ℝ)*δ ≤
      |dev q u| + (L:ℝ)*δ * (if NearCount q δ u then (1:ℝ) else 0) := by
    intro u
    by_cases h : NearCount q δ u
    · simp only [ite_eq_left h,mul_one]
      exact le_add_of_nonneg_left (abs_nonneg _)
    rw [ite_eq_right h,mul_zero,add_zero]
    exact le_of_not_ge h
  have hh := E_mono hq hi
  rw [E_const,E_add,E_mul] at hh
  have hs : √(L:ℝ) ≤ L*δ/2 := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    rw [div_le_iff₀ (by positivity)] at hL
    nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) L)]
  unfold prob
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)*δ by positivity)
  linarith only [hs,hh,mean_abs_upper hq L]

def SafeEnd (q δ : ℝ) (u : Bits L) :=
  NearCount q δ u ∧ Above slope (-1) 0 u

lemma many_safe_ends (hq : Bias q) (hδ : 0 < δ) (hm : q+δ < slope) :
    ∀ᶠ L in atTop, (slope-q-δ)/2 ≤ prob (n := L) q (SafeEnd q δ) := by
  filter_upwards [near_count hq hδ,eventually_gt_atTop 0] with L hL hn
  have hb := rotation_bound hq slope_bias
    (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
    (NearCount (L := L) q δ) (fun u v h => by rw [NearCount,NearCount,dev,dev,h])
    (D := (L:ℝ)*(slope-q-δ)) (by
      intro w hw
      have hu := (abs_le.mp hw).2
      rw [dev,count] at hu
      rw [height]
      linarith)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  refine le_trans ?_ hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)

lemma safe_end_keeps (ht : n ≤ t) (h : (t:ℝ)*slope < w + ((t-n:ℕ):ℝ)*(q-δ))
    {u : Bits (t-n)} (hu : SafeEnd q δ (revBits u)) :
    keep safe n w t u := by
  have hL := (abs_le.mp hu.1).1
  rw [dev,count_rev] at hL
  have hf : (t:ℝ) * slope < ↑(w+count u : ℕ) := by
    rw [Nat.cast_add]
    linarith
  refine ⟨(bar_iff _ _).mpr hf,?_⟩
  intro i hi
  have hp := hu.2 (t-n-i) (by omega)
  rw [height_rev (e := 1) _ (by omega),Nat.sub_sub_self hi] at hp
  rw [start]
  rw [height,height, Nat.cast_sub ht] at hp
  rw [Nat.cast_add,count] at hf
  rw [height]
  linarith

lemma fair_lower (hq : Tilt q) {u : Bits L} (hu : NearCount q δ u) :
    exp (-(L:ℝ)*score (q+δ) q) * wt q u ≤ (1:ℝ)/2^L := by
  rw [← fair_word hq u,weight_log hq]
  apply mul_le_mul_of_nonneg_right _ (wt_pos hq.bias _).le
  have hh := (abs_le.mp hu).2
  rw [dev] at hh
  rw [exp_le_exp,linear_score hq.bias]
  linarith only [mul_le_mul_of_nonneg_right hh (odds_nonneg hq.bias hq.1.le)]

theorem viable_lower (hq : Tilt q) (hδ : 0 < δ) (hm : q+δ < slope) :
    ∀ᶠ L in atTop, ∀ n w t : ℕ, n ≤ t → t-n = L →
      (t:ℝ)*slope < (w:ℝ) + (L:ℝ)*(q-δ) →
      exp (-(L:ℝ)*score (q+δ) q) * ((slope-q-δ)/2) ≤ chance safe n w t := by
  filter_upwards [many_safe_ends hq.bias hδ hm] with L hL n w t ht he hh
  subst L
  refine (mul_le_mul_of_nonneg_left hL (exp_pos _).le).trans ?_
  rw [← prob_rev, prob_sum,mul_sum,chance,fair]
  apply sum_le_sum
  intro u _
  by_cases hu : SafeEnd q δ (revBits u)
  · rw [ite_eq_left hu,ite_eq_left (safe_end_keeps ht hh hu)]
    apply fair_lower hq
    have hv := hu.1
    rwa [NearCount,dev,count_rev] at hv
  rw [ite_eq_right hu,mul_zero]
  split <;> positivity

end

end Collatz.Local
