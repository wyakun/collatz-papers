module

public import Collatz.Exchange.BlockLaw
public import Collatz.Matching.Weights
public import Collatz.Fourier.Perturb

/-!
# Simultaneous conditional bounds for both circle coordinates

A single error on each fibre works for the two coordinates and for any
function within the indicated tolerance. Absolute values are taken before
averaging the fibre errors. The exponents h,p are fixed in that average.
-/

@[expose] public section

namespace Collatz.Exchange.BlockLaw

open Finset Filter Fourier Rees Matching GapLaw Precision Real
open Matching.Fibres

noncomputable section

variable {d s h p : ℕ} {ε B A u v : ℝ}

lemma squared_budget (hs : 3*v*d ≤ (s:ℝ))
    (hc : radius v d / radius (2*v) d ≤ GapLaw.loss A d) :
    (radius v d)^2 * (1 / (N s:ℝ)) ≤ GapLaw.loss A d := by
  have hn : radius v d * radius (2*v) d ≤ (N s:ℝ) := by
    rw [radius_eq,radius_eq,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      N,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h₁ := radius_pos v d
  have h₂ := radius_pos (2*v) d
  apply le_trans _ hc
  calc
    _ ≤ (radius v d)^2 * (1 / (radius v d * radius (2*v) d)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hn) (sq_nonneg _)
    _ = _ := by field_simp

lemma near_band (hv : v ≤ u) (hs : 3*v*d ≤ (s:ℝ))
    (hc : radius v d / radius (2*v) d ≤ GapLaw.loss A d)
    (P : Sample Word) (x : Word → ℝ)
    (hx : ∀ W ∈ P.labels, |signal (schedule d) s h p W - x W| ≤ 1 / (N s:ℝ)) :
    P.error x (cutoff v d) ≤
      P.error (signal (schedule d) s h p) (cutoff u d) + 4*π*GapLaw.loss A d := by
  apply (P.move_error hx (by positivity) (Nat.floor_le (radius_pos v d).le)).trans
  apply add_le_add (P.error_mono (Nat.succ_le_succ (Nat.floor_mono (radius_mono hv d))) _)
  rw [mul_assoc (4*π)]
  exact mul_le_mul_of_nonneg_left (squared_budget hs hc) (by positivity)

theorem conditional_coordinates (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (hb : 0 < B) (ha : 0 < A) :
    ∃ u v C : ℝ, 0 < u ∧ 0 < v ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ s : ℕ, ε*d ≤ (s:ℝ) → (s:ℝ) ≤ (1-ε)*d →
      ∃ J, DisjointPairs d J ∧ ∀ h p : ℕ, (h:ℝ) ≤ B*d → (p:ℝ) ≤ B*d →
        ∀ (β : Type) [DecidableEq β] (g : Word → β), Stable J g →
        ∃ e : Cell s d g → ℝ, (∀ t, 0 ≤ e t) ∧
          (∑ t : Cell s d g, mass g t * e t) ≤ C * GapLaw.loss A d ∧
          ∀ t, Windows (law g t) d s h p v (e t) ∧
            ∀ x : Word → ℝ,
              (∀ W ∈ (law g t).labels, |signal (schedule d) s h p W - x W| ≤ 1/(N s:ℝ)) →
              (law g t).error x (cutoff u d) ≤ e t := by
  obtain ⟨u,v,C,hu,hv,hC,H⟩ := conditional_windows lines logs he hb ha
  obtain ⟨r,hr,_,hr₁,hr₂⟩ := shrink (show 0 < ε/3 by positivity) hu
  refine ⟨r,v,C+C+4*π,hr,hv,by positivity,?_⟩
  filter_upwards [H,smoothing_decay hr A,eventually_gt_atTop (0:ℕ)] with d hd hL hd'
  intro s hlo hhi
  have hds : (0:ℝ) < d := by positivity
  have hs : 0 < s := by exact_mod_cast (mul_pos he hds).trans_le hlo
  have ht : s ≤ d := by exact_mod_cast hhi.trans (show (1-ε)*d ≤ (d:ℝ) by nlinarith)
  have hrd := (mul_le_mul_of_nonneg_right (show 3*r ≤ ε by linarith) hds.le).trans hlo
  obtain ⟨J,hm,hJ⟩ := hd s hlo hhi
  refine ⟨J,hm,?_⟩
  intro h p hh hp β inst g hg
  obtain ⟨hY,e,he₀,hmean,hwin⟩ := hJ h p hh hp β g hg
  let z := fun t : Cell s d g => (law g t).error (signal (schedule d) s h p) (cutoff u d)
  have hz (t) : 0 ≤ z t := Sample.error_nonneg _ _ _
  have hc := loss_pos A hd'
  refine ⟨fun t => e t + z t + 4*π*GapLaw.loss A d,?_,?_,?_⟩
  · intro t
    exact add_nonneg (add_nonneg (he₀ t) (hz t)) (by positivity)
  · simp only [mul_add,sum_add_distrib,← sum_mul,mass_one hs ht,one_mul]
    change (∑ t, mass g t * e t) + (∑ t, mass g t * z t) + 4*π*GapLaw.loss A d ≤ _
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add hmean hY) le_rfl
  intro t
  constructor
  · intro x hx a w b h₁ h₂ h₃ D hi ho
    have hw := (one_div_pos.mpr (radius_pos v d)).le.trans h₂
    exact (hwin t x hx a w b h₁ h₂ h₃ D hi ho).trans
      (mul_le_mul_of_nonneg_left (by linarith [hz t,show 0 ≤ 4*π*GapLaw.loss A d by positivity]) hw)
  intro x hx
  exact (near_band (by linarith : r ≤ u) hrd hL _ x hx).trans
    (add_le_add (le_add_of_nonneg_left (he₀ t)) le_rfl)

end

end Collatz.Exchange.BlockLaw
