module

public import Records.Descent

/-! Two distinct conclusions for actual orbits, with independent future precision budgets. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {P : Finset ℕ} {n m k j X : ℕ} {R z δ t H : ℝ}
variable {D a b η : ℝ}

structure Outcomes (P : Finset ℕ) (n m : ℕ) (D R δ : ℝ) : Prop where
  nonempty : P.Nonempty
  life : ∀ k : ℕ, 0 < k → k-1 ≤ m →
    ((remain P n k).card:ℝ) ≤ lifeC R * exp (-lifeRate δ*k) * P.card
  descent : ∀ η : ℝ, 0 < η → η < 2-log 3/log 2 →
    ∀ J k : ℕ, 0 < J → 2*k ≤ m →
    ((failures P η n J k).card:ℝ) ≤ fallC D R η δ*exp (-fall η δ*J)*P.card
  descent_bits : ∀ η a : ℝ, 0 < η → 2*(log 3/log 2+η-1) < a → a ≤ 2 →
    ∀ J k : ℕ, 0 < J → a*k ≤ m →
    ((failures P η n J k).card:ℝ) ≤
      downC D R*series (bitRate a η δ)*exp (-bitRate a η δ*J)*P.card

lemma outcomes {W : ℕ → Request} (hn : 0 < n) (hd : 0 < δ)
    (h : Law (pool W D n t) n m z R δ) : Outcomes (pool W D n t) n m D R δ := by
  have hx (X : ℕ) (hp : X ∈ pool W D n t) : X%2=1 ∧ time n X ∈ Band.slots D n := by
    obtain ⟨hs,_,hr⟩ := (mem_pool hn).mp hp
    exact ⟨hr.1,hs⟩
  exact ⟨h.exists_start,fun _ => h.lifespan,
    fun _ he hu _ _ hj hm => h.fall hx hm he hu hd hj,
    fun _ _ he hg ha _ _ hj hm => h.descent_bits hx hd he hg ha hm hj⟩

theorem actual_orbits (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ D₀ u : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧
    ∀ D : ℝ, D₀ ≤ D → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop, ∀ (A : Request) (m : ℕ) (t : ℝ),
        A.Valid α D n → A.need n (m+1) ≤ v*n → 0 ≤ t → t ≤ u →
        Outcomes (sample A D n t) n m D R δ := by
  obtain ⟨D₀,u,hd,hu,hu',hh⟩ := integer_law lines logs
  refine ⟨D₀,u,hd,hu,hu',?_⟩
  intro α ha ha'
  obtain ⟨v,δ,hv,hδ,h⟩ := hh α ha ha'
  refine ⟨v,δ,hv,hδ,?_⟩
  intro D hD
  obtain ⟨R,hR,hs⟩ := h D hD
  refine ⟨R,hR,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with n hh' hn
  intro A m t hA hp ht ht'
  exact outcomes hn hδ (hh' A m t hA hp ht ht')

/-- A record at any later depth has to pass through the last affordable test. -/
def later (P : Finset ℕ) (n k : ℕ) :=
  P.filter fun X => ∃ j ≥ k, retained (n+j) 0 X

lemma later_eq (P : Finset ℕ) (n : ℕ) (hk : 0 < k) : later P n k = remain P n k := by
  ext X
  constructor
  · intro h
    obtain ⟨hp,j,hj,hr⟩ := mem_filter.mp h
    exact beyond P n hk hj le_rfl (mem_filter.mpr ⟨hp,hr⟩)
  intro h
  obtain ⟨hp,hr⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hp,k,le_rfl,hr⟩

theorem Outcomes.lifetime (h : Outcomes P n m D R δ) (hk : 0 < k) :
    ((later P n k).card:ℝ) ≤ lifeC R*exp (-lifeRate δ*(min k (m+1):ℕ))*P.card := by
  have hu : 0 < min k (m+1) := lt_min hk (Nat.succ_pos _)
  rw [later_eq _ _ hk]
  have he : remain P n k ⊆ remain P n (min k (m+1)) :=
    beyond P n hu (min_le_left _ _) le_rfl
  exact (Nat.cast_le.mpr (card_le_card he)).trans (h.life _ hu (by omega))

end Starts

end
end Collatz.B2
