module

public import Records.FutureLaw

/-! The translated integer law (I+) and a common set of constants for all later applications. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {n S m X b : ℕ} {t H D α v C c δ : ℝ} {A : Request} {W : ℕ → Request}
variable {P : Finset ℕ} {z R u B : ℝ} {j : ℕ}

structure Ready (α D v δ u c B C : ℝ) (n : ℕ) : Prop where
  valid : Transfer α D v C δ n
  band : ∀ t ≤ u, Band.Bounds D c B t n
  hd : 0 ≤ D
  hc : 0 < c
  hB : 0 < B
  hC : 0 < C
  small : C * ratio D c * err n ≤ 1/3

theorem prepare (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ D₀ u : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧
    ∀ D : ℝ, D₀ ≤ D → ∃ c B C : ℝ, 0 < c ∧ 0 < B ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Ready α D v δ u c B C n := by
  obtain ⟨D₀,u,_,hd,hu,hu',_,_,hb⟩ := Band.band_mass
  refine ⟨D₀,u,hd,hu,hu',?_⟩
  intro a ha ha'
  obtain ⟨v,δ,hv,hδ,ht⟩ := transfer lines logs ha ha'
  refine ⟨v,δ,hv,hδ,?_⟩
  intro D hD
  have hd' := hd.le.trans hD
  obtain ⟨c,B,hc,hB,h₁⟩ := hb D hD
  obtain ⟨C,hC,h₂⟩ := ht D hd'
  refine ⟨c,B,C,hc,hB,hC,?_⟩
  filter_upwards [h₁,h₂,relative_small (mul_pos hC (ratio_pos hd' hc))
    (by norm_num : (0:ℝ)<1/3)] with n hn hn' hs
  exact ⟨hn',hn,hd',hc,hB,hC,hs⟩

lemma Ready.interval (h : Ready α D v δ u c B C n)
    (ha : A.Valid α D n) (hp : A.need n (m+1) ≤ v*n) (ht : 0 ≤ t) (hu : t ≤ u) :
    Law (pool (fun _ => A) D n t) n m ((A.Y/A.price 0)*Band.density D n t)
      (C*ratio D c) δ := by
  rw [← fixed_main]
  exact h.valid.law (fun _ _ => ⟨ha,hp⟩) ht h.hd h.hc h.hC h.small
    (fixed_balance h.hd h.hc ha.hy (h.band t hu))

lemma Ready.flat {w : ℝ} (h : Ready α D v δ u c B C n)
    (hp : Budget W α D v n m) (hw : 0 < w)
    (he : ∀ S ∈ Band.slots D n, unitWeight (W S) S = w)
    (ht : 0 ≤ t) (hu : t ≤ u) :
    Law (pool W D n t) n m (w*Band.mass D n t) (C*ratio D c) δ := by
  rw [← flat_main he]
  exact h.valid.law hp ht h.hd h.hc h.hC h.small
    (flat_balance h.hd h.hc hw he (h.band t hu))

def sample (A : Request) (D : ℝ) (n : ℕ) (t : ℝ) :=
  pool (fun _ => A) D n t

lemma mem_sample (hn : 0 < n) :
    X ∈ sample A D n t ↔ time n X ∈ Band.slots D n ∧ A.accepts X ∧ retained n t X :=
  mem_pool hn

theorem integer_law (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ D₀ u : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧
    ∀ D : ℝ, D₀ ≤ D → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop, ∀ (A : Request) (m : ℕ) (t : ℝ),
        A.Valid α D n → A.need n (m+1) ≤ v*n → 0 ≤ t → t ≤ u →
        Law (sample A D n t) n m (A.Y/A.price 0*Band.density D n t) R δ := by
  obtain ⟨D₀,u,hd,hu,hu',hh⟩ := prepare lines logs
  refine ⟨D₀,u,hd,hu,hu',?_⟩
  intro a ha ha'
  obtain ⟨v,δ,hv,hδ,h⟩ := hh a ha ha'
  refine ⟨v,δ,hv,hδ,?_⟩
  intro D hD
  obtain ⟨c,B,C,hc,_,hC,hs⟩ := h D hD
  refine ⟨C*ratio D c,mul_pos hC (ratio_pos (hd.le.trans hD) hc),?_⟩
  filter_upwards [hs] with n hn
  exact fun _ _ _ => hn.interval

end Starts

end
end Collatz.B2
