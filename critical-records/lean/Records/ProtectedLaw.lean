module

public import Records.CountV

/-! Counting with additional observations. Both the matching family and the layout are chosen before the event. In particular any event on the two reserved parts may be used. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Rees

open Scale (rateV)

theorem observed_Aplus (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) {α K : ℝ} (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ M : MatchingAt, Valid M ∧ ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ (S : ℕ) (cs : List Cut), |(S:ℝ)-log 3/log 2*n| ≤ D →
      Windows α K n S cs → 1/GapLaw.radius c n ≤ volume cs →
      ∃ g : Layout S cs, g.Room (α/5000) K n ∧ g.Fixed ⌊α*n/4⌋₊ ∧
      ∀ (o : Sides) (t : ℝ), 0 ≤ t → ∀ A, g.observes M A →
        let E := tests (l := S) o cs n
        let F := fun x : Bits S => actual n t x ∧ A x
        |(multiplicity (fun x => F x ∧ E x):ℝ) - volume cs * multiplicity F| ≤
          C * volume cs * (3:ℝ)^(theta*n) * rateV n := by
  obtain ⟨M,hM,c,hc,H⟩ := selection_V lines logs hα hu hK
  refine ⟨M,hM,c,hc,?_⟩
  intro D hD
  obtain ⟨C,V,hC,hV,h⟩ := H D hD
  refine ⟨(C+V)*exp (D*|log (1-Rates.slope)|),by positivity,?_⟩
  filter_upwards [h,Scale.duration (mul_nonneg hD (log_pos (by norm_num : (1:ℝ)<2)).le)]
    with n h htime
  intro S cs hs hw hv
  obtain ⟨B,U,ε,_,_,_,h⟩ := h
  obtain ⟨g,hr,hf,hp⟩ := h S cs hs hw hv
  refine ⟨g,hr,hf,?_⟩
  intro o t ht A ha E F
  have hn := (htime S (duration_log hs)).1
  have hh := (hp o t ht).2.2.2.2.2 A ha
  apply (count_transfer (P := F) (E := E) (fun _ hx => hx.1.1) hn hs hh).trans
  exact le_of_eq (by ring)

abbrev Event (p : ℕ) := ℕ → Bits p → Bits p → Prop

def readEnds {p S : ℕ} (A : Event p) (x : Bits S) := A S (front p x) (ending p x)

lemma reads_both {p S : ℕ} {cs : List Cut} (g : Layout S cs) (h : g.Fixed p)
    (M : MatchingAt) (A : Event p) : g.observes M (readEnds A) := by
  intro x y hxy ha
  obtain ⟨h₁,h₂⟩ := h.2 _ x y hxy
  rw [readEnds,← h₁,← h₂]
  exact ha

end Band

end
end Collatz.B2
