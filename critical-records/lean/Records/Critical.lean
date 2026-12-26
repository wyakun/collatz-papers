module

public import Records.Irregular

/-! A finite bound for (V) on the concrete word events. Only the untested mass of mixed orbits and the two costs of explicitly described residual witnesses remain to be estimated. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Rees GapLaw
variable {α η K : ℝ} {l d n : ℕ} {cs : List Cut}

def unsettled (g : Layout (l+d) cs) (M : MatchingAt) (n p m J b R g₀ : ℕ)
    (t B U ε q : ℝ) (x : Bits (l+d)) :=
  proxy g M n p m J t B U ε x ∧ ¬actual n t x ∧ leftover l n m b R g₀ t ε q x

def expenses (C η : ℝ) (g : Layout (l+d) cs) (M : MatchingAt) (n p m J b R g₀ : ℕ)
    (t B U ε q : ℝ) (o : Sides) :=
  (2 * (cs.length * small η n) +
    charge (tests o cs n) (volume cs) (unsettled g M n p m J b R g₀ t B U ε q)) +
    2 * volume cs * prob slope (g.missed M n (actual n t) (screen n p m J t B U ε)) +
    blockError C n cs + (candidates l b R).card * (driftPrice b g₀ q + odds^g₀) *
      (3^cs.length+1) * volume cs

theorem critical_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hα : 0 < α) (hK : 0 < K) :
    ∃ M : MatchingAt, Valid M ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut} (g : Layout (l+d) cs),
        g.Room η K n → (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs →
        1/radius c n ≤ volume cs →
        ∀ (p m J b R g₀ : ℕ) (t B U ε q : ℝ) (o : Sides), 0 ≤ t → 0 < ε →
        let E := tests (l := l+d) o cs n
        let F := actual (S := l+d) n t
        let G := proxy g M n p m J t B U ε
        let D := expenses C η g M n p m J b R g₀ t B U ε q o
        discrepancy F G E (volume cs) ≤ D ∧
        |prob slope (fun x => F x ∧ E x) - volume cs * prob slope F| ≤
          blockError C n cs + D := by
  obtain ⟨M,hM,c,C,hc,hC,hm⟩ := orbit_linear lines logs hη hα hK
  refine ⟨M,hM,c,C,hc,hC,?_⟩
  filter_upwards [hm,eventually_gt_atTop 0] with n hm hn
  intro l d cs g h hl hs hw p m J b R g₀ t B U ε q o ht he E F G D
  let P := screen (S := l+d) n p m J t B U ε
  have hu := hm g h hl hs hw b R g₀ q o F P (fun _ hx => hx.1)
  have hv := (g.width h).1.le
  have hp : orbitPrice C g M n b R g₀ q o F P ≤ D := by
    apply add_le_add _ le_rfl
    apply add_le_add _ le_rfl
    apply add_le_add _ le_rfl
    apply (charge_mono E hv (fun _ hx => balance_cover g M hn ht he hx)).trans
    apply (charge_union E hv _ _).trans
    exact add_le_add (g.irregular_charge h E) le_rfl
  exact ⟨hu.1.trans hp,hu.2.trans (add_le_add le_rfl hp)⟩

end
end Collatz.B2
