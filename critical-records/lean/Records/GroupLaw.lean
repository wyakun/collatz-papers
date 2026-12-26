module

public import Records.SignedGroup

/-! The joint conditional law on each group, for any bounded signed function visible on its observations. The matching family is chosen before all scales, exteriors and rotations. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Groups
open Rees Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning Fourier Fourier.Ordered
open GapLaw (radius radius_pos loss)

variable {m l d s p : ℕ} {i : Cut} {cs : List Cut} {J : MatchingAt} {v B δ : ℝ}

variable {η K A : ℝ} {n : ℕ}

lemma upgrade (g : Layout l cs) (h : g.Room η K n) (hr : g.Ready J B v δ)
    (ε : ℕ → ℝ) (hf : ∀ d : ℕ, η*n ≤ d → 0 < d → FibreAt J B v (ε d) d ∧ 0 ≤ ε d) :
    ready J B v ε g := by
  induction g with
  | nil => trivial
  | ext g _ ih => exact ih h hr
  | @block m cs g d i ih =>
    obtain ⟨hg,_,hh,_⟩ := h
    obtain ⟨hr,_,ho,hd,hp⟩ := hr
    exact ⟨ih hg hr,(hf _ hh hd).1,ho,hd,(hf _ hh hd).2,hp⟩

theorem conditional_groups (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hη : 0 < η) (hK : 0 < K) (hA : 0 < A) :
    ∃ J : MatchingAt, Valid J ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ} {cs : List Cut} (g : Layout l cs),
        g.Room η K n → 1/radius c n ≤ volume cs →
        ∀ u : Bits l, g.regular u → ∀ (o : Sides) (f : Bits l → ℝ),
          visible g J f → (∀ y, |f y| ≤ 1) →
          controlled o cs (conditionalWord g u) f (cost (fun d => C*GapLaw.loss A d) g) := by
  obtain ⟨J,v,C,hv,hC,H⟩ := choose_fibres lines logs (show 0 < 2*K/η by positivity) hA
  obtain ⟨D,hD⟩ := eventually_atTop.mp H
  obtain ⟨N,hN⟩ := exists_nat_gt ((D:ℝ)/η)
  refine ⟨safe J,safe_valid J,min v (1/3600)*η,C,by positivity,hC,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  intro l cs g h hw u hu o f hf hf'
  have hx (d : ℕ) (hd : η*n ≤ d) : D ≤ d ∧ 0 < d := by
    have h₁ := (div_le_iff₀ hη).mp (hN.le.trans (by exact_mod_cast hn : (N:ℝ) ≤ n))
    rw [mul_comm] at h₁
    exact ⟨by exact_mod_cast h₁.trans hd,by
      exact_mod_cast (by positivity : 0 < η*(n:ℝ)).trans_le hd⟩
  have hf₀ (d : ℕ) (hd : η*n ≤ d) : FibreAt (safe J) (2*K/η) v C d := by
    obtain ⟨h₁,h₂⟩ := hx d hd
    apply (hD d h₁).safe_family.raise
    unfold GapLaw.loss
    apply mul_le_of_le_one_right hC.le
    have hh : (1:ℝ) ≤ d := by exact_mod_cast h₂
    exact (one_div_le_one_div_of_le one_pos (one_le_rpow hh hA.le)).trans (by norm_num)
  apply signed_group g (upgrade g h (g.ready h hη hK hp hv hf₀ hw) _ ?_) u hu o f hf hf'
  exact fun d hd hd' => ⟨(hD _ (hx d hd).1).safe_family,
    (mul_pos hC (GapLaw.loss_pos A hd')).le⟩

end Groups

end
end Collatz.B2
