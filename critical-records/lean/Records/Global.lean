module

public import Records.Propagation
public import Records.Critical

/-! The global-barrier part of the actual comparison error. The union of the affected orbits inherits weak survival, even if a matching can touch the first bit. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {S n : ℕ} {cs : List Cut} {t B : ℝ} {M : MatchingAt}

def low (B : ℝ) (x : Bits S) := ∃ i ≤ S, walk x i < -B

def sinking (g : Layout S cs) (M : MatchingAt) (n : ℕ) (t B : ℝ) :=
  g.missed M n (actual n t) (fun x => ¬low B x)

lemma orbit_live {g : Layout S cs} (hm : Valid M) (hn : 0 < n) {x : Bits S}
    (h : ∃ z, g.same M x z ∧ actual n t z) : live (1/16) (1/8) x := by
  obtain ⟨z,hz,ha⟩ := h
  exact (g.moves hm ((g.same_equiv M).symm hz)).live (actual_live hn ha)

lemma orbit_low {g : Layout S cs} (hm : Valid M) {x : Bits S}
    (h : ∃ z, g.same M x z ∧ ¬¬low B z) : ∃ i ≤ S, walk x i ≤ -(B-log 3) := by
  obtain ⟨z,hz,ha⟩ := h
  obtain ⟨i,hi,ht⟩ := not_not.mp ha
  have he := (g.moves hm hz).level_le hi
  refine ⟨i,hi,?_⟩
  rw [walk_eq] at ht ⊢
  unfold level at he
  linarith only [ht,mul_le_mul_of_nonneg_right he (log_pos (by norm_num : (1:ℝ)<3)).le]

theorem global_bound :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ {S n : ℕ} {cs : List Cut} (g : Layout S cs) (M : MatchingAt) (t B : ℝ),
      Valid M → 0 < n → |n*log 3-S*log 2| ≤ D →
      prob slope (sinking g M n t B) ≤ C * exp (-κ*B) * decay S := by
  obtain ⟨κ,hk,H⟩ := weak_survival (show (0:ℝ)<1/16 by norm_num)
  refine ⟨κ,hk,?_⟩
  intro D hD
  obtain ⟨C,hc,H⟩ := H D hD
  refine ⟨C*(1+1/8)*exp (κ*log 3),by positivity,?_⟩
  intro S n cs g M t B hm hn he
  apply le_trans _ ((H S (1/8) (B-log 3) (by norm_num)).trans _)
  · apply prob_mono slope_bias
    intro x hx
    refine ⟨orbit_live hm hn hx.2.2.1,?_,orbit_low hm hx.2.2.2⟩
    rw [walk,show ones x S=n from hx.2.1]
    exact he
  rw [show -κ*(B-log 3)=κ*log 3 + -κ*B by ring,exp_add]
  exact le_of_eq (by ring)

def otherMiss (g : Layout S cs) (M : MatchingAt) (n : ℕ) (t B : ℝ) (P : Bits S → Prop)
    (x : Bits S) := g.missed M n (actual n t) P x ∧ ∀ y, g.same M x y → ¬low B y

lemma missed_split (g : Layout S cs) (M : MatchingAt) (n : ℕ) (t B : ℝ)
    (P : Bits S → Prop) :
    prob slope (g.missed M n (actual n t) P) ≤ prob slope (sinking g M n t B) +
      prob slope (otherMiss g M n t B P) := by
  apply (remove_event _ _).trans
  apply add_le_add le_rfl
  apply prob_mono slope_bias
  rintro x ⟨hx,he⟩
  exact ⟨hx,fun y hy hl => he ⟨hx.1,hx.2.1,hx.2.2.1,y,hy,not_not.mpr hl⟩⟩

end
end Collatz.B2
