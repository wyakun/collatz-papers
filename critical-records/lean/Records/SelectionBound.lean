module

public import Records.Orbit

/-! Simultaneous finite comparison and selection. The matching and the cell budget are chosen before all pointwise tests and all candidate budgets. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Rees GapLaw
variable {η α K : ℝ} {n l d : ℕ} {cs : List Cut}

def blockError (C : ℝ) (n : ℕ) (cs : List Cut) :=
  volume cs * ((2:ℝ)^cs.length-1) * (C * loss 8 n)

def orbitPrice (C : ℝ) (g : Layout (l+d) cs) (J : MatchingAt)
    (n b R g₀ : ℕ) (q : ℝ) (o : Sides) (F P : Bits (l+d) → Prop) :=
  charge (tests o cs n) (volume cs) (balance g J n b R g₀ q F P) +
    2 * volume cs * prob slope (g.missed J n F P) + blockError C n cs +
    (candidates l b R).card * (driftPrice b g₀ q + odds^g₀) *
      (3^cs.length+1) * volume cs

lemma lower_precision {a c w : ℝ} (h : c ≤ a) (hw : 1/radius c n ≤ w) :
    1/radius a n ≤ w := by
  refine le_trans (one_div_le_one_div_of_le (radius_pos _ _) ?_) hw
  rw [radius_eq,radius_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem orbit_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hα : 0 < α) (hK : 0 < K) :
    ∃ J : MatchingAt, Valid J ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut} (g : Layout (l+d) cs),
        g.Room η K n → (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs →
        1/radius c n ≤ volume cs →
        ∀ (b R g₀ : ℕ) (q : ℝ) (o : Sides) (F P : Bits (l+d) → Prop),
        (∀ z, F z → count z = n) →
        let E := tests (l := l+d) o cs n
        let G := g.core J n P
        let D := orbitPrice C g J n b R g₀ q o F P
        discrepancy F G E (volume cs) ≤ D ∧
        |prob slope (fun x => F x ∧ E x) - volume cs * prob slope F| ≤
          blockError C n cs + D := by
  obtain ⟨J,hJ,v,C,hv,hC,hg⟩ := grouped_linear lines logs hη hK (show (0:ℝ)<8 by norm_num)
  obtain ⟨u,hu,hr⟩ := residual_windows lines logs hα hK
  refine ⟨J,hJ,min v u,C,lt_min hv hu,hC,?_⟩
  filter_upwards [hg,hr] with n hg hr
  intro l d cs g h hl hs hw b R g₀ q o F P hF E G D
  have hw' := (g.width h).1.le
  let A := g.missed J n F P
  let B := balance g J n b R g₀ q F P
  have h₁ : |prob slope (fun x => G x ∧ E x) - volume cs * prob slope G| ≤
      blockError C n cs :=
    hg g h (lower_precision (min_le_left _ _) hw) o G g.core_accept (fun _ hx => hx.2.1)
  have h₂ : |prob slope (fun x => A x ∧ E x) - volume cs * prob slope A| ≤
      blockError C n cs :=
    hg g h (lower_precision (min_le_left _ _) hw) o A g.missed_accept (fun _ hx => hx.2.1)
  have h₃ := hr hl hs (lower_precision (min_le_right _ _) hw)
    b R g₀ q F G E (fun x => A x ∨ B x) (fun _ he => tests_cell he)
    (orbit_cover g J b R g₀ q F P hF)
  have hd : discrepancy F G E (volume cs) ≤ D := by
    apply h₃.trans
    apply add_le_add _ le_rfl
    apply (charge_union E hw' A B).trans
    change charge E (volume cs) A + charge E (volume cs) B ≤
      charge E (volume cs) B + 2 * volume cs * prob slope A + blockError C n cs
    unfold charge
    linarith only [(abs_le.mp h₂).2]
  exact ⟨hd,(comparison F G E hw').trans (add_le_add h₁ hd)⟩

end
end Collatz.B2
