module

public import Records.Miss
public import Records.Reserves

/-! The full finite tested and untested estimate for real records rejected by the comparison. It has no remaining event term. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real Rees GapLaw
variable {η K : ℝ}

theorem missed_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hK : 0 < K) :
    ∃ M : MatchingAt, Valid M ∧ ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
      ∀ D : ℝ, 0 ≤ D → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ {S : ℕ} {cs : List Cut} (g : Layout S cs),
        g.Room η K n → 1/radius c n ≤ volume cs → |n*log 3-S*log 2| ≤ D →
        ∀ (p m J k : ℕ) (t B U ε : ℝ) (o : Sides),
        g.Fixed p → 0 < m → m < n → J ≤ m → k ≤ S → k+m ≤ n →
        4*(m+1) ≤ p → S*exp (-U)/3 ≤ ε → 4*ε < 1/3^k → 0 ≤ B → 0 ≤ U →
        charge (tests o cs n) (volume cs)
          (fun x => actual n t x ∧ ¬proxy g M n p m J t B U ε x) ≤
        2 * (cs.length * small η n) +
          (2 * volume cs * missCost A κ S n p k J m B U + blockError C n cs) := by
  obtain ⟨M,hv,c,C,hc,hC,H⟩ := grouped_linear lines logs hη hK (show (0:ℝ)<8 by norm_num)
  obtain ⟨κ,hk,hr⟩ := miss_price
  refine ⟨M,hv,c,C,κ,hc,hC,hk,?_⟩
  intro D hD
  obtain ⟨A,ha,hr⟩ := hr D hD
  refine ⟨A,ha,?_⟩
  filter_upwards [H] with n h
  intro S cs g hg hw hd p m J k t B U ε o hf hm hmn hj hks hkn hp ht hk' hb hu
  let F := actual (S := S) n t
  let P := screen (S := S) n p m J t B U ε
  let E := tests (l := S) o cs n
  let L := g.missed M n F P
  have hw' := (g.width hg).1.le
  have he : |prob slope (fun x => L x ∧ E x) - volume cs * prob slope L| ≤
      blockError C n cs := h g hg hw o L g.missed_accept (fun _ hx => hx.2.1)
  have hx (x : Bits S) (h : F x ∧ ¬g.core M n P x) : ¬g.regular x ∨ L x :=
    or_iff_not_imp_left.mpr (fun hu => g.missed_of (not_not.mp hu) h.1.1 h.1 h.2)
  apply (charge_mono E hw' hx).trans
  apply (charge_union E hw' _ _).trans
  apply add_le_add (g.irregular_charge hg E)
  have hm' : prob slope L ≤ missCost A κ S n p k J m B U :=
    hr g M p m J k t B U ε hv hf hm hmn hj hks hkn hp ht hk' hb hu hd
  unfold charge
  linarith only [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hm' hw']

end
end Collatz.B2
