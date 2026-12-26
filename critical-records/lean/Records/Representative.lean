module

public import Records.Frame

/-! The orbit core can be read at a single representative, with only the two walk barriers required on the entire orbit. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {S p n m J : ℕ} {cs : List Cut} {M : MatchingAt} {t B U ε : ℝ}
    {x : Bits S}

theorem proxy_iff {g : Layout S cs} (hg : g.Fixed p) :
    proxy g M n p m J t B U ε x ↔
      g.regular x ∧ screen n p m J t B U ε x ∧
      ∀ y, g.same M x y → barriers m J B U y := by
  constructor
  · exact fun h => ⟨h.1,g.core_self h,fun y hy => (h.2.2 y hy).2.2.1⟩
  rintro ⟨hr,⟨hres,⟨i,hi,hrc,ho⟩,_,hc,X,hX,hb⟩,hw⟩
  have hip : i < p := by
    have h₁ := hrc.1
    rw [front_count hi] at h₁
    by_contra! h
    have h₂ := ones_mono x h hi
    have h₃ := hres.2.1
    omega
  have hp := hg.1
  have hp' : 0 < p := by omega
  refine ⟨hr,hc,?_⟩
  intro y hy
  obtain ⟨hf,he⟩ := hg.2 M x y hy
  have hcy := (g.same_data hy).1
  have h₁ : front i x = front i y := by
    rw [← front_nested hip.le hp,← front_nested hip.le hp y,hf]
  have h₂ : input y i = input x i := by
    rw [← input_front hp y i hip,← input_front hp x i hip,hf]
  have hy' : ∃ Y, reads y Y := by
    apply reads_exists (hp'.trans_le hp)
    rw [← front_eq hp hf hp',← hX.1]
    simp [bits,hX.2.start_odd]
  obtain ⟨Y,hY⟩ := hy'
  refine ⟨reserve_transport hres hf he,⟨i,hi,h₁ ▸ hrc,by rw [h₂]; exact ho⟩,
    hw y hy,hcy.symm.trans hc,Y,hY,?_⟩
  have ht := shared_table hp he hres.2.2 hX.1 hY.1
  have hgain : gain y = gain x := by rw [gain,gain,hcy]
  rw [← ht,hgain,← boundary_fixed hres hcy hf he]
  exact hb

end
end Collatz.B2
