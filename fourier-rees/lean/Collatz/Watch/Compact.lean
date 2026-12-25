module

public import Collatz.Watch.Discount

/-!
# The compact record estimate from one observation
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- Proposition 3.3 at fixed density range and fixed price. The
moment and the code apply to the entire word space, including words
on which a later admissibility test will fail. -/
theorem single {d β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hw : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ, d ≤ p → p ≤ 1-d → Decay p β b C) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ D : ℕ, ∀ p : ℝ, d ≤ p → p ≤ 1-d →
      ∀ u e : ℕ, ∃ J : ℤ → Bits (2*D) → ℝ,
        (∀ k, E p (fun x => exp (-β * seen (grid u e x) k D + 2*J k x)) ≤ B) ∧
        ∀ x, Code (grid u e x) (D/3) (fun k => J k x) B := by
  obtain ⟨b,C,hb,hC,hp⟩ := hw
  obtain ⟨q,hq,hq',ht⟩ := strict_factor hβ (price_pos hb hC)
  let c := exp (-β)+q*price b C
  let a := q*(b/4)
  have ha : 0 < a := by unfold a; positivity
  let B := max (max 2 (21/a)) (1/(1-c))
  have hB : 2 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hc : 21 ≤ B*a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨B,hB,?_⟩
  intro D p hlo hhi u e
  have hp' : Bias p := ⟨hd.trans_le hlo,by linarith⟩
  have hy : InitialBound p β a c :=
    ((hp p hlo hhi).moment hp' hb hC).shrink hβ hp' hq.le hq'
  let J (k : ℤ) (x : Bits (2*D)) := a*charge (grid u e x) k (D/3)
  refine ⟨J,?_,?_⟩
  · intro k
    have he := restart_bound hp' hβ hy ht (D/3) D (by omega) (2*D) le_rfl u e k
    simpa only [J,whole,mul_assoc] using he.trans (le_max_right _ _ : 1/(1-c) ≤ B)
  intro x
  exact coding (Exchange.short x u e (by omega)) (fun j _ => gain _ _ _ j) ha hB hc

/-- The form used in the segment argument, restricted to admissible words. -/
theorem compact (hw : Observation) : Compact := by
  intro d β hd hβ
  obtain ⟨B,hB,h⟩ := single hd hβ (hw d β hd hβ)
  refine ⟨B,hB,Eventually.of_forall ?_⟩
  intro D p hlo hhi h₀ e w
  obtain ⟨J,hJ,hc⟩ := h D p hlo hhi (w+h₀) e
  refine ⟨J,?_,fun x _ => hc x⟩
  intro k
  apply le_trans _ (hJ k)
  have hp : Bias p := ⟨hd.trans_le hlo,by linarith⟩
  apply E_mono hp
  intro x
  rw [discounted]
  split
  · rfl
  exact (exp_pos _).le

end

end Collatz.Watch
