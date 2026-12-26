module

public import Records.EnergyLaw
public import Records.ReserveTV
public import Records.AllPatterns

/-! One band width and one positive margin for all main statements. All thresholds, including those for the energy calculation, are quantified inside the conclusion. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Starts

/-- Both translated intervals and duration-dependent requests of common weight. -/
def IntegerStatement (D₀ u : ℝ) :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧
    ∀ D ≥ D₀, ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t ≤ u →
        (∀ A : Request, A.Valid α D n → A.need n (m+1) ≤ v*n →
          Law (sample A D n t) n m (A.Y/A.price 0*Band.density D n t) R δ ∧
          Outcomes (sample A D n t) n m D R δ) ∧
        (∀ (W : ℕ → Request) (w : ℝ), Budget W α D v n m → 0 < w →
          (∀ S ∈ Band.slots D n, unitWeight (W S) S = w) →
          Law (pool W D n t) n m (w*Band.mass D n t) R δ ∧
          Outcomes (pool W D n t) n m D R δ)

def MassStatement (D₀ u : ℝ) :=
  (∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
    ∃ S ∈ Band.slots D₀ n, ∀ t ≤ u, b*Band.size n ≤ Band.number n S t) ∧
  ∀ D ≥ D₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n in atTop, ∀ t ≤ u, Band.Bounds D c C t n

def ReserveStatement (D₀ u : ℝ) :=
  ∀ α K : ℝ, 0 < α → α ≤ 1 → 0 < K →
    ∃ c : ℝ, 0 < c ∧ ∀ D ≥ D₀, ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop, ∀ (cs : ℕ → List Cut) (o : ℕ → Sides) (w t : ℝ),
        1/GapLaw.radius c n ≤ w →
        (∀ S ∈ Band.slots D n, Windows α K n S (cs S) ∧ volume (cs S) = w) →
        0 ≤ t → t ≤ u → Band.Matched n ⌊α*n/4⌋₊ D t w R cs o

def EnergyStatement (D₀ u : ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ D ≥ D₀, ∃ c B K L M : ℝ, 0 < c ∧ 0 < B ∧ 0 < K ∧ 0 < L ∧ 0 < M ∧
      ∀ᶠ n in atTop, Energy.Results D u a b c B K L M n

lemma Energy.Results.lower_margin {D u t a b c B K L M : ℝ} {n : ℕ}
    (h : Energy.Results D u a b c B K L M n) (ht : t ≤ u) :
    Energy.Results D t a b c B K L M n := by
  refine ⟨h.hn,h.range_le,h.scale,h.approximate,fun l hl => ?_,h.future⟩
  apply (h.attrition l hl).trans
  unfold Energy.loss
  apply sum_le_sum_of_subset_of_nonneg
  · intro X hx
    obtain ⟨hp,hu,hz⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hp,ht.trans hu,hz⟩
  exact fun _ _ _ => Energy.term_nn _ _

/-- Theorems 1.1 through 1.4 and the truncated energy estimates, simultaneously. -/
theorem records (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ D₀ u : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧ MassStatement D₀ u ∧
      IntegerStatement D₀ u ∧ ReserveStatement D₀ u ∧ EnergyStatement D₀ u := by
  obtain ⟨D₁,u₁,b₁,hd,hu,hu',hb,h₁,h₂⟩ := Band.band_mass
  obtain ⟨D₂,u₂,_,hv,_,hi⟩ := prepare lines logs
  obtain ⟨D₃,u₃,_,hw,_,hr⟩ := Band.band_digits lines logs
  obtain ⟨D₄,u₄,a,b,_,hz,_,ha,hb',he⟩ := Energy.energy_law lines logs
  let D₀ := max (max D₁ D₂) (max D₃ D₄)
  let u := min (min u₁ u₂) (min u₃ u₄)
  have hD : D₁ ≤ D₀ ∧ D₂ ≤ D₀ ∧ D₃ ≤ D₀ ∧ D₄ ≤ D₀ := by unfold D₀; exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  have ht : u ≤ u₁ ∧ u ≤ u₂ ∧ u ≤ u₃ ∧ u ≤ u₄ := by unfold u; exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨D₀,u,hd.trans_le hD.1,by unfold u; positivity,ht.1.trans hu',⟨⟨b₁,hb,?_⟩,?_⟩,?_,?_,
    a,b,ha,hb',?_⟩
  · filter_upwards [h₁] with n h
    obtain ⟨S,hS,h⟩ := h
    exact ⟨S,Band.slots_mono hD.1 n hS,fun _ h' => h _ (h'.trans ht.1)⟩
  · intro D hd'
    obtain ⟨c,C,hc,hC,H⟩ := h₂ D (hD.1.trans hd')
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [H] with n h
    exact fun _ h' => h _ (h'.trans ht.1)
  · intro α hα hα'
    obtain ⟨v,δ,hv,hδ,H⟩ := hi α hα hα'
    refine ⟨v,δ,hv,hδ,fun D hd' => ?_⟩
    obtain ⟨c,B,C,hc,_,hC,H⟩ := H D (hD.2.1.trans hd')
    refine ⟨C*ratio D c,mul_pos hC (ratio_pos ((hd.le.trans hD.1).trans hd') hc),?_⟩
    filter_upwards [H] with n h
    intro m t ht₀ htu
    have htu' := htu.trans ht.2.1
    constructor
    · intro A hA hp
      have hL := h.interval hA hp ht₀ htu'
      exact ⟨hL,outcomes h.valid.hn hδ hL⟩
    intro W w hp hw' he'
    have hL := h.flat hp hw' he' ht₀ htu'
    exact ⟨hL,outcomes h.valid.hn hδ hL⟩
  · intro α K hα hα' hK
    obtain ⟨c,hc,H⟩ := hr α K hα hα' hK
    refine ⟨c,hc,fun D hd' => ?_⟩
    obtain ⟨R,hR,H⟩ := H D (hD.2.2.1.trans hd')
    refine ⟨R,hR,?_⟩
    filter_upwards [H] with n h
    exact fun cs o w t hw' hv' ht₀ htu => h cs o w t hw' hv' ht₀ (htu.trans ht.2.2.1)
  intro D hd'
  obtain ⟨c,B,K,L,M,hc,hB,hK,hL,hM,H⟩ := he D (hD.2.2.2.trans hd')
  refine ⟨c,B,K,L,M,hc,hB,hK,hL,hM,?_⟩
  filter_upwards [H] with n h
  exact h.lower_margin ht.2.2.2

end
end Collatz.B2
