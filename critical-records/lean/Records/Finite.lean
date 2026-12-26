module

public import Records.ObservedEvents

/-! Selection for records with a numerical right hand side. The two replacements, the mixed-orbit estimate and the comparison law use one common precision and one matching family. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
open GapLaw (radius)
variable {η α K : ℝ}

def finitePrice (C A κ η : ℝ) (cs : List Cut) (l d n p m J k L b Q H R g₀ W : ℕ)
    (B U a : ℝ) :=
  (2 * (cs.length * small η n) +
    (largePrice (l+d) n W L + warningPrice a l H R b Q)*(3^cs.length+1)*volume cs) +
    2 * volume cs * missCost A κ (l+d) n p k J m B U +
    blockError C n cs + (candidates l H R).card * (driftPrice H g₀ Q + odds^g₀) *
      (3^cs.length+1) * volume cs

theorem finite_V (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hα : 0 < α) (hK : 0 < K) :
    ∃ M : MatchingAt, Valid M ∧ ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
      ∀ D : ℝ, 0 ≤ D → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut} (g : Layout (l+d) cs),
        g.Room η K n → (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs →
        1/radius c n ≤ volume cs → |n*log 3-((l+d:ℕ):ℝ)*log 2| ≤ D →
        ∀ (p m J k L E₀ b Q H R u g₀ W f : ℕ) (t B U ε a : ℝ) (o : Sides),
        g.Fixed p → 0 < m → m < n → J ≤ m → k ≤ l+d → k+m ≤ n →
        4*(m+1) ≤ p → ((l+d:ℕ):ℝ)*exp (-U)/3 ≤ ε → 4*ε < 1/3^k →
        0 ≤ t → 0 ≤ B → 0 ≤ U → 0 < ε →
        ShortBudget (l+d) n m J l L E₀ b Q H R u B U ε a → 0 < a → a ≤ 1/2 →
        spanCost n (l+d) B ε ≤ W → (L:ℝ)+f ≤ α*n/4 → decay^f ≤ volume cs →
        let E := tests (l := l+d) o cs n
        let F := actual (S := l+d) n t
        let G := proxy g M n p m J t B U ε
        let P := finitePrice C A κ η cs l d n p m J k L b Q H R g₀ W B U a
        discrepancy F G E (volume cs) ≤ P ∧
        |prob slope (fun x => G x ∧ E x) - volume cs * prob slope G| ≤ blockError C n cs ∧
        |prob slope (fun x => F x ∧ E x) - volume cs * prob slope F| ≤
          blockError C n cs + P ∧
        ∀ A, g.observes M A →
          |prob slope (fun x => (F x ∧ A x) ∧ E x) -
            volume cs * prob slope (fun x => F x ∧ A x)| ≤ blockError C n cs + P := by
  obtain ⟨M,hM,v,C,hv,hC,hg⟩ := grouped_linear lines logs hη hK (show (0:ℝ)<8 by norm_num)
  obtain ⟨z,hz,hr⟩ := residual_windows lines logs hα hK
  obtain ⟨y,hy,hs⟩ := settle lines logs hα hK
  obtain ⟨κ,hκ,hm⟩ := miss_price
  refine ⟨M,hM,min v (min z y),C,κ,lt_min hv (lt_min hz hy),hC,hκ,?_⟩
  intro D hD
  obtain ⟨A,hA,hm⟩ := hm D hD
  refine ⟨A,hA,?_⟩
  filter_upwards [hg,hr,hs,eventually_gt_atTop 0] with n hg hr hs hn
  intro l d cs g h hl hc hw hd p m J k L E₀ b Q H R u g₀ W f t B U ε a o
    hf hm' hmn hj hks hkn hp ht' hk ht hb hu he hshort ha ha' hW hgap hvol E F G P
  have hw' := (g.width h).1.le
  have hv' := lower_precision (min_le_left _ _) hw
  have hzy := lower_precision (min_le_right _ _) hw
  let V := screen (S := l+d) n p m J t B U ε
  let X := g.missed M n F V
  let Y := balance g M n H R g₀ Q F V
  have h₁ : |prob slope (fun x => G x ∧ E x) - volume cs * prob slope G| ≤
      blockError C n cs := hg g h hv' o G g.core_accept (fun _ hx => hx.2.1)
  have h₂ : |prob slope (fun x => X x ∧ E x) - volume cs * prob slope X| ≤
      blockError C n cs := hg g h hv' o X g.missed_accept (fun _ hx => hx.2.1)
  have h₃ := hr hl hc (lower_precision (min_le_left _ _) hzy)
    H R g₀ Q F G E (fun x => X x ∨ Y x) (fun _ he => tests_cell he)
    (orbit_cover g M H R g₀ Q F V (fun _ hx => hx.1))
  have h₄ := hs g M hl hc (lower_precision (min_le_right _ _) hzy)
    p m J L E₀ b Q H R u g₀ W f t B U ε a o hshort hm' ha ha' hW hgap hvol
  have hx : prob slope X ≤ missCost A κ (l+d) n p k J m B U :=
    hm g M p m J k t B U ε hM hf hm' hmn hj hks hkn hp ht' hk hb hu hd
  have hy' : charge E (volume cs) Y ≤ 2 * (cs.length * small η n) +
      (largePrice (l+d) n W L + warningPrice a l H R b Q)*(3^cs.length+1)*volume cs := by
    apply (charge_mono E hw' (fun _ hx => balance_cover g M hn ht he hx)).trans
    apply (charge_union E hw' _ _).trans
    exact add_le_add (g.irregular_charge h E) h₄
  have bound : discrepancy F G E (volume cs) ≤ P := by
    apply h₃.trans
    apply add_le_add _ le_rfl
    apply (charge_union E hw' X Y).trans
    apply (add_le_add le_rfl hy').trans
    unfold charge
    linarith only [(abs_le.mp h₂).2,mul_le_mul_of_nonneg_left hx hw']
  refine ⟨bound,h₁,(comparison F G E hw').trans (add_le_add h₁ bound),?_⟩
  exact observed_comparison g hw' g.core_accept (fun _ hx => hx.2.1) bound
    (fun Q hQ hcount => hg g h hv' o Q hQ hcount)

end
end Collatz.B2
