module

public import Collatz.Exchange.LargeShifts
public import Collatz.Matching.Observed
public import Collatz.Fourier.Translated

/-!
# Conditional Fourier and interval laws on a fixed-density block

The order of the quantifiers matters. The matching is independent of both
shifts, of the observation and of the interval. Once the shifts and the
observation are given, the error on a fibre is uniform in the interval,
in its rotation and in the choice of the nearby coordinate.
-/

@[expose] public section

namespace Collatz.Exchange.BlockLaw

open Finset Filter Fourier Rees Matching GapLaw Precision
open Matching.Fibres

noncomputable section

variable {α : Type*} [DecidableEq α] {d s F h p : ℕ} {J : Finset ℕ}
    {g : Word → α} {ε B A C v u : ℝ}

/-- Both the right and left coordinates are within this allowance. -/
def Near (d s h p : ℕ) (x : Word → ℝ) : Prop :=
  ∀ W ∈ words s d, |signal (schedule d) s h p W - x W| ≤ 1/(N s:ℝ)

theorem right_near (d s h p : ℕ) : Near d s h p (signal (schedule d) s h p) := by
  intro W _
  rw [sub_self,abs_zero]
  positivity

theorem left_near (hs : 0 < s) (d h p : ℕ) :
    Near d s h p (fun W => (schedule d W).X s h p) := by
  intro W _
  obtain ⟨ha,hb⟩ := (schedule d W).compare hs h p
  rw [signal,abs_of_pos ha]
  have hn := N_real s
  have hk : (1:ℝ) ≤ K h p := by exact_mod_cast (show 1 ≤ K h p from K_pos h p)
  exact hb.le.trans (one_div_le_one_div_of_le hn (le_mul_of_one_le_right hn.le hk))

/-- Uniformity on every cell, with a cell-dependent relative error e.
The interval sits in [0,1] after any rotation. Endpoints may be included
or excluded, even if a point lands exactly on a grid boundary. -/
def Windows (P : Sample Word) (d s h p : ℕ) (v e : ℝ) : Prop :=
  ∀ x : Word → ℝ, Near d s h p x →
    ∀ a w r : ℝ, 0 ≤ a → 1 / radius v d ≤ w → a+w ≤ 1 →
    ∀ D : Word → Prop,
    (∀ W ∈ P.labels, a < Sample.rotate (x W) r → Sample.rotate (x W) r < a+w → D W) →
    (∀ W ∈ P.labels, D W → a ≤ Sample.rotate (x W) r ∧ Sample.rotate (x W) r ≤ a+w) →
    |P.prob D - w| ≤ w * e

def budget (z L : ℝ) := z + 6 * L * (1+z)

theorem per_cell (hv : 0 < v) (hu : 6*v ≤ u)
    (hs : 2*v*d ≤ (s:ℝ)) (hc : radius v d / radius (2*v) d ≤ GapLaw.loss A d)
    (t : Cell s d g) (h p : ℕ) :
    Windows (law g t) d s h p v
      (budget ((law g t).error (signal (schedule d) s h p) (cutoff u d)) (GapLaw.loss A d)) := by
  intro x hx a w r ha hw hb D hi ho
  have hr : 1 ≤ radius (2*v) d := radius_large (by positivity) d
  have hn : radius (2*v) d ≤ (N s:ℝ) := by
    rw [radius_eq,N,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have hr' := radius_pos v d
  have hr'' := radius_pos (2*v) d
  have hw' : 0 ≤ w := (one_div_pos.mpr hr').le.trans hw
  have he : 1 / radius (2*v) d ≤ w * GapLaw.loss A d := by
    have ht := mul_le_mul hw hc (by positivity) hw'
    rw [show 1 / radius v d * (radius v d / radius (2*v) d) = 1 / radius (2*v) d by
      field_simp] at ht
    exact ht
  have hx' (W) (hW : W ∈ (law g t).labels) :
      |signal (schedule d) s h p W - x W| ≤ 1 / radius (2*v) d :=
    (hx W (Fibres.mem hW)).trans (one_div_le_one_div_of_le hr'' hn)
  refine ((law g t).translated _ _ hr (cube hu d) _ hx' r a w ha hw' hb D hi ho).trans ?_
  have hm := (law g t).error_nonneg (signal (schedule d) s h p) (cutoff u d)
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 6)) (add_nonneg zero_le_one hm)
  unfold budget
  linarith only [this]

theorem average_budget (hs : 0 < s) (ht : s ≤ d)
    (z : Cell s d g → ℝ) {L : ℝ} (hL : 0 ≤ L) (hC : C * L ≤ 1)
    (he : (∑ t : Cell s d g, mass g t * z t) ≤ C * L) :
    (∑ t : Cell s d g, mass g t * budget (z t) L) ≤ (C+12) * L := by
  have h :
      (∑ t : Cell s d g, mass g t * budget (z t) L) =
        (∑ t : Cell s d g, mass g t * z t) +
        6 * L * ((∑ t : Cell s d g, mass g t) + ∑ t : Cell s d g, mass g t * z t) := by
    rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    unfold budget
    ring
  rw [h,mass_one hs ht]
  linarith only [he,mul_le_mul_of_nonneg_left (he.trans hC) hL]

/-- One matching, every bounded initial shift, every invariant observation.
This retains the absolute sum *inside* the expectation and also gives
simultaneous interval bounds with an integrable relative error. -/
theorem conditional_windows (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (hb : 0 < B) (ha : 0 < A) :
    ∃ u v C : ℝ, 0 < u ∧ 0 < v ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ s : ℕ, ε*d ≤ (s:ℝ) → (s:ℝ) ≤ (1-ε)*d →
      ∃ J, DisjointPairs d J ∧ ∀ h p : ℕ, (h:ℝ) ≤ B*d → (p:ℝ) ≤ B*d →
        ∀ (β : Type) [DecidableEq β] (g : Word → β), Stable J g →
        (∑ t : Cell s d g, mass g t *
          (law g t).error (signal (schedule d) s h p) (cutoff u d)) ≤ C * GapLaw.loss A d ∧
        ∃ e : Cell s d g → ℝ, (∀ t, 0 ≤ e t) ∧
          (∑ t : Cell s d g, mass g t * e t) ≤ C * GapLaw.loss A d ∧
          ∀ t, Windows (law g t) d s h p v (e t) := by
  have hg := rate_pos δ_pos δ_lt
  obtain ⟨u,C,hu,hC,hsum⟩ := LargeShifts.uniform lines logs he hb hg ha
  obtain ⟨v,hv,_,hv',hu'⟩ := shrink (show 0 < ε/2 by positivity) hu
  refine ⟨u,v,C+12,hu,hv,by positivity,?_⟩
  filter_upwards [hsum,smoothing_decay hv A,make_small ha one_pos C,
    eventually_gt_atTop (0:ℕ)] with d hd hσ hsmall hd'
  intro s hlow hhigh
  have hds : (0:ℝ) < d := by positivity
  have hs : 0 < s := by exact_mod_cast (mul_pos he hds).trans_le hlow
  have ht : s ≤ d := by
    exact_mod_cast hhigh.trans (show (1-ε)*d ≤ (d:ℝ) by nlinarith)
  obtain ⟨J,hm,hj⟩ := hd s hlow hhigh hs ht
  refine ⟨J,hm,?_⟩
  intro h p hh hp β inst g hG
  let z := fun t : Cell s d g =>
    (law g t).error (signal (schedule d) s h p) (cutoff u d)
  have hbound : (∑ t : Cell s d g, mass g t * z t) ≤ C * GapLaw.loss A d :=
    (conditional_band hs ht hm hG δ_pos δ_lt h p _).trans (hj h p hh hp)
  have hL := loss_pos A hd'
  refine ⟨hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hL.le),
    fun t => budget (z t) (GapLaw.loss A d),?_,average_budget hs ht z hL.le hsmall hbound,?_⟩
  · intro t
    have hp' : 0 ≤ z t := Sample.error_nonneg _ _ _
    unfold budget
    positivity
  intro t
  have hlen : 2*v*d ≤ (s:ℝ) :=
    (mul_le_mul_of_nonneg_right (show 2*v ≤ ε by linarith) hds.le).trans hlow
  exact per_cell hv hu' hlen hσ t h p

end

end Collatz.Exchange.BlockLaw
