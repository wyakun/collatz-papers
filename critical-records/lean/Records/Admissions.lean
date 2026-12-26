module

public import Records.Absorb

/-! The false-positive side separately, for the very same comparison that gives (V). It has no cost for irregular groups or for a bridge in the middle. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
open GapLaw (radius)
variable {α K : ℝ}

theorem false_price (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut}
      (g : Layout (l+d) cs) (M : MatchingAt),
      (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs → 1/radius c n ≤ volume cs →
      ∀ (p m J L E b Q H R u g₀ W f : ℕ) (t B U ε a : ℝ) (o : Sides),
      ShortBudget (l+d) n m J l L E b Q H R u B U ε a → 0 < m → 0 < a → a ≤ 1/2 →
      spanCost n (l+d) B ε ≤ W → (L:ℝ)+f ≤ α*n/4 → decay^f ≤ volume cs →
      0 ≤ t →
      charge (tests o cs n) (volume cs)
        (fun x => proxy g M n p m J t B U ε x ∧ ¬actual n t x) ≤
        (largePrice (l+d) n W L + warningPrice a l H R b Q +
          (candidates l H R).card * (driftPrice H g₀ Q + odds^g₀))*(3^cs.length+1)*volume cs := by
  obtain ⟨v,hv,hs⟩ := settle lines logs hα hK
  obtain ⟨z,hz,hr⟩ := residual_windows lines logs hα hK
  refine ⟨min v z,lt_min hv hz,?_⟩
  filter_upwards [hs,hr,eventually_gt_atTop 0] with n hs hr hn
  intro l d cs g M hl hc hw p m J L E b Q H R u g₀ W f t B U ε a o h hm ha hu hW hgap hvol ht
  let A (x : Bits (l+d)) := proxy g M n p m J t B U ε x ∧ ¬actual n t x
  let F := tests (l := l+d) o cs n
  have h₁ := hs g M hl hc (lower_precision (min_le_left _ _) hw) p m J L E b Q H R u g₀ W f
    t B U ε a o h hm ha hu hW hgap hvol
  have h₂ := hr hl hc (lower_precision (min_le_right _ _) hw) H R g₀ Q A (fun _ => False)
    F (unsettled g M n p m J H R g₀ t B U ε Q) (fun _ he => tests_cell he)
    (by
      intro x y he
      have hp : A (Fin.append x y) := by simpa only [iff_false,not_not] using he
      by_cases hq : competing n H R g₀ Q x y
      · exact .inr ⟨(count_append x y).symm.trans hp.1.2.1,hq⟩
      obtain ⟨X,Z,k,D,hw⟩ := false_positive hn ht h.eps hp.1 hp.2
      exact .inl ⟨hp.1,hp.2,excluded_witness hw hp.1.2.1 (by simpa only [joinPred_apply])⟩)
  simp only [discrepancy,iff_false,not_not] at h₂
  apply h₂.trans
  apply (add_le_add h₁ le_rfl).trans
  exact le_of_eq (by ring)

namespace Scale
variable {n l d : ℕ} {cs : List Cut} {δ κ C : ℝ} {z : Params}

theorem Good.false_absorb (h : Good δ κ C n z) (hn : 0 < n) (hl : δ*n ≤ l)
    (ht : l ≤ n) (hs : ((l+d:ℕ):ℝ) ≤ 3*n) (hw : 0 < volume cs) :
    (largePrice (l+d) n z.W z.L + warningPrice (a n) l z.H z.R (trial n) z.Q +
      (candidates l z.H z.R).card * (driftPrice z.H z.g z.Q + odds^z.g))*(3^cs.length+1)*volume cs
        ≤ 5*(3^cs.length+1)*volume cs/(n:ℝ)^3 := by
  obtain ⟨h₁,h₂⟩ := h.run l hl ht
  have hh := add_le_add (add_le_add (h.large _ hs) h₁) h₂
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) hw.le).trans
  have he : unit n = 1/(n:ℝ)^3 := by
    rw [unit,neg_mul,exp_neg,one_div]
    congr 1
    simpa using exp_nat_mul (x n) 3 |>.trans
      (congrArg (fun y : ℝ => y^3) (exp_log (show 0 < (n:ℝ) by positivity)))
  rw [he]
  exact le_of_eq (by ring)

end Scale

end
end Collatz.B2
