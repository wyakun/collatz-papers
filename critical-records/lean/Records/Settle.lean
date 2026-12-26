module

public import Records.LongPrice

/-! Tested and untested residual costs, with the same comparison event and the same candidate list in both applications. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
open GapLaw (radius)
variable {η α K c : ℝ} {n l d : ℕ} {cs : List Cut}

theorem settle (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut}
      (g : Layout (l+d) cs) (M : MatchingAt),
      (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs → 1/radius c n ≤ volume cs →
      ∀ (p m J L E b Q H R u g₀ W f : ℕ) (t B U ε a : ℝ) (o : Sides),
      ShortBudget (l+d) n m J l L E b Q H R u B U ε a → 0 < m → 0 < a → a ≤ 1/2 →
      spanCost n (l+d) B ε ≤ W → (L:ℝ)+f ≤ α*n/4 → decay^f ≤ volume cs →
      charge (tests o cs n) (volume cs) (unsettled g M n p m J H R g₀ t B U ε Q) ≤
        (largePrice (l+d) n W L + warningPrice a l H R b Q)*(3^cs.length+1)*volume cs := by
  obtain ⟨v,hv,hh⟩ := shortening_linear lines logs (show 0 < α/4 by positivity) hK
  obtain ⟨z,hz,hp⟩ := competition_linear lines logs (show 0 < α/2 by positivity) hK
  refine ⟨min v z,lt_min hv hz,?_⟩
  filter_upwards [hh,hp,eventually_gt_atTop 0] with n hh hp hn
  intro l d cs g M hl hs hw p m J L E b Q H R u g₀ W f t B U ε a o h hm ha hu hW hgap hvol
  have hd : DepthLaw (α/4) K v n := hh
  have hw₁ := lower_precision (min_le_left _ _) hw
  have hw₂ := lower_precision (min_le_right _ _) hw
  have fit := hs.spaced hα hn hl
  have hw' := fit.vol.1.le
  let A := largeShift (S := l+d) n L W
  let P := pastOnly (S := l+d) n l H R b Q a
  let Tst := tests (l := l+d) o cs n
  have h₁ := hd.price hα hn hs hw₁ hgap hvol W Tst (fun _ ht => tests_cell ht)
  have h₂ : prob slope A ≤ largePrice (l+d) n W L := by
    have hs' : Windows α K n (l+d) [] := by simp [Windows]
    have he : volume cs ≤ volume [] := by simpa [volume] using fit.vol.2
    have h' := hd.price hα hn hs' (hw₁.trans he) hgap (hvol.trans he) W (fun _ => True)
      (fun _ _ => by simp [cell])
    simpa [volume] using h'
  let Y := warningPast (l := l) a H R b Q
  have ht := warning_bound ha hu l H R b Q
  have h₃ : prob slope (fun x => P x ∧ Tst x) ≤
      warningPrice a l H R b Q * (3^cs.length*volume cs) := by
    have h' := hp fit hw₂ (∅ : Finset Unit) (fun _ _ => ⟨0,0,0⟩) Y 0
      (fun x => P x ∧ Tst x) (by
        intro x y hxy
        obtain ⟨⟨hc,hy⟩,hh'⟩ := hxy
        rw [count_append] at hc
        rw [front_append] at hy
        exact ⟨⟨hc,tests_cell hh'⟩,.inl hy⟩)
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  have h₄ : prob slope P ≤ warningPrice a l H R b Q := by
    apply le_trans _ ht
    rw [← front_prob (n := l+d) (by omega : l ≤ l+d)]
    exact prob_mono slope_bias fun _ hx => hx.2
  apply (charge_mono Tst hw' (fun _ hx => four_cases h hm hW hx)).trans
  apply (charge_union Tst hw' A P).trans
  apply (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hw'))
    (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ hw'))).trans
  exact le_of_eq (by ring)

end
end Collatz.B2
