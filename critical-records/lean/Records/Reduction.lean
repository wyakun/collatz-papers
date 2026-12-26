module

public import Records.Miss

/-! A finite reduction of (V) for records. The only remaining event cost is the tested and untested cost of the explicitly described uncharged veto witnesses. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real Rees GapLaw
variable {l d n : ℕ} {η α K : ℝ} {cs : List Cut}

/-- Only the residual false positives require a further event estimate. -/
def priceV (C A κ η : ℝ) (g : Layout (l+d) cs) (M : MatchingAt)
    (n p m J k b R g₀ : ℕ) (t B U ε q : ℝ) (o : Sides) :=
  (2 * (cs.length * small η n) +
    charge (tests o cs n) (volume cs) (unsettled g M n p m J b R g₀ t B U ε q)) +
    2 * volume cs * missCost A κ (l+d) n p k J m B U +
    blockError C n cs + (candidates l b R).card * (driftPrice b g₀ q + odds^g₀) *
      (3^cs.length+1) * volume cs

theorem reduction_V (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hα : 0 < α) (hK : 0 < K) :
    ∃ M : MatchingAt, Valid M ∧ ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
      ∀ D : ℝ, 0 ≤ D → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut} (g : Layout (l+d) cs),
        g.Room η K n → (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs →
        1/radius c n ≤ volume cs → |n*log 3-((l+d:ℕ):ℝ)*log 2| ≤ D →
        ∀ (p m J k b R g₀ : ℕ) (t B U ε q : ℝ) (o : Sides),
        g.Fixed p → 0 < m → m < n → J ≤ m → k ≤ l+d → k+m ≤ n →
        4*(m+1) ≤ p → ((l+d:ℕ):ℝ)*exp (-U)/3 ≤ ε → 4*ε < 1/3^k →
        0 ≤ t → 0 ≤ B → 0 ≤ U → 0 < ε →
        let E := tests (l := l+d) o cs n
        let F := actual (S := l+d) n t
        let G := proxy g M n p m J t B U ε
        let P := priceV C A κ η g M n p m J k b R g₀ t B U ε q o
        discrepancy F G E (volume cs) ≤ P ∧
        |prob slope (fun x => F x ∧ E x) - volume cs * prob slope F| ≤
          blockError C n cs + P := by
  obtain ⟨M,hv,c,C,hc,hC,H⟩ := critical_linear lines logs hη hα hK
  obtain ⟨κ,hk,hr⟩ := miss_price
  refine ⟨M,hv,c,C,κ,hc,hC,hk,?_⟩
  intro D hD
  obtain ⟨A,ha,hr⟩ := hr D hD
  refine ⟨A,ha,?_⟩
  filter_upwards [H] with n h
  intro l d cs g hg hl hs hw hd p m J k b R g₀ t B U ε q o hf hm hmn hj hks hkn hp' ht' hk' ht hb hu he E F G P
  have H := h g hg hl hs hw p m J b R g₀ t B U ε q o ht he
  have hp : expenses C η g M n p m J b R g₀ t B U ε q o ≤ P := by
    apply add_le_add _ le_rfl
    apply add_le_add _ le_rfl
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (hr g M p m J k t B U ε hv hf hm hmn hj hks hkn hp' ht' hk' hb hu hd)
      (mul_nonneg (by norm_num) (g.width hg).1.le)
  exact ⟨H.1.trans hp,H.2.trans (add_le_add le_rfl hp)⟩

end
end Collatz.B2
