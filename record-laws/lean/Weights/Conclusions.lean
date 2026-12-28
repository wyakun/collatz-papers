module

public import Weights.BandRatio
public import Weights.Partition
public import Weights.Loss
public import Weights.Negative
public import Weights.Support
public import Weights.Passage

/-! Consequences with the same constants and indices as the statements in Sections 1 and 7. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Histories Rates
open Bridge (decay decay_pos)

def JumpLaw (s : ℝ) : Prop :=
  (∀ n, jumpMoment s n = jumpScale s n * marked s n) ∧
  (∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ n in atTop,
    l*(jumpScale s n*model s n) ≤ jumpMoment s n ∧
      jumpMoment s n ≤ C*(jumpScale s n*model s n)) ∧
  (s < critical → ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ n in atTop,
    l*(Energy.lambda^n * decay n) ≤ jumpMoment s n ∧
      jumpMoment s n ≤ C*(Energy.lambda^n * decay n))

lemma Law.jump_law {s : ℝ} (h : Law s (model s)) (hs : 0 < s) : JumpLaw s := by
  refine ⟨jump_factor hs,h.jumps hs,?_⟩
  intro hl
  obtain ⟨l,C,hl',hC,H⟩ := h.jumps hs
  refine ⟨l,C,hl',hC,?_⟩
  filter_upwards [H] with n hn
  rw [model,ite_eq_left hl,cancellation,order_one] at hn
  exact hn

theorem joint_laws (cert : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ε < theta ∧ ∀ s : ℝ, theta-ε ≤ s → Law s (model s) ∧ JumpLaw s := by
  obtain ⟨ε,he,ht,h⟩ := partition cert
  exact ⟨ε,he,ht,fun s hs => ⟨h s hs,(h s hs).jump_law ((sub_pos.mpr ht).trans_le hs)⟩⟩

theorem joint_near :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ p/2 ∧ ∀ s : ℝ, critical-δ ≤ s → Law s (model s) ∧ JumpLaw s := by
  obtain ⟨δ,hδ,hd,h⟩ := near_transition
  refine ⟨δ,hδ,hd,fun s hs => ⟨h s hs,(h s hs).jump_law ?_⟩⟩
  linarith only [critical_eq, theta_pos, hd, hδ, hs]

/-- The new score in column n and the sum over all columns strictly after n. -/
theorem arrivals_at (cert : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (l * (Energy.lambda^n * decay n) ≤ admitted 1 n ∧
        admitted 1 n ≤ C * (Energy.lambda^n * decay n)) ∧
      (l * (Energy.lambda^n * decay n) ≤ future n ∧
        future n ≤ C * (Energy.lambda^n * decay n)) ∧
      (l * (Energy.lambda^n * decay n) ≤ jumpMoment 1 n ∧
        jumpMoment 1 n ≤ C * (Energy.lambda^n * decay n)) := by
  obtain ⟨_,l,C,_,hl,hC,H⟩ := law_one cert
  obtain ⟨u,V,hu,hV,G⟩ := all_births cert
  obtain ⟨v,W,hv,hW,J⟩ := (law_one cert).jumps zero_lt_one
  refine ⟨min (min l u) v,max (max C V) W,by positivity,by positivity,?_⟩
  filter_upwards [H,G,J] with n h₁ h₂ h₃
  have hp := (orderAt_pos 1 n).le
  have hj : jumpScale 1 n * orderAt 1 n = orderAt 1 n := cancellation _ _
  rw [hj] at h₃
  rw [← order_one]
  have lower {b a : ℝ} (hb : min (min l u) v ≤ b) (ha : b*orderAt 1 n ≤ a) :=
    (mul_le_mul_of_nonneg_right hb hp).trans ha
  have upper {b a : ℝ} (hb : b ≤ max (max C V) W) (ha : a ≤ b*orderAt 1 n) :=
    ha.trans (mul_le_mul_of_nonneg_right hb hp)
  exact ⟨⟨lower ((min_le_left _ _).trans (min_le_left _ _)) h₁.2.1,
      upper ((le_max_left _ _).trans (le_max_left _ _)) (h₁.2.2.1.trans h₁.2.2.2)⟩,
    ⟨lower ((min_le_left _ _).trans (min_le_right _ _)) (h₂.1.trans h₂.2.1),
      upper ((le_max_right _ _).trans (le_max_left _ _)) h₂.2.2⟩,
    ⟨lower (min_le_right _ _) h₃.1,upper (le_max_right _ _) h₃.2⟩⟩

theorem central_survival :
    ∃ u l C : ℝ, 0 < u ∧ 0 < l ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    l*(rt n)⁻¹ ≤ survive Rates.slope u n ∧
    survive Rates.slope u n ≤ survive Rates.slope 0 n ∧
    survive Rates.slope 0 n ≤ C*(rt n)⁻¹ := by
  obtain ⟨u,l,hu,hl,H⟩ := center_lower
  obtain ⟨C,hC,G⟩ := center_upper
  refine ⟨u,l,C,hu,hl,hC,?_⟩
  filter_upwards [H,eventually_gt_atTop 0] with n h hn
  exact ⟨h,survive_mono slope_bias hn le_rfl le_rfl hu.le,G n hn 0 le_rfl⟩

end
end Collatz.Weights
