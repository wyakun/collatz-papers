module

public import Records.Synthesis
public import Records.Short

/-! The translated interval in the first example, with a variable exponential saving in length. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

theorem short_law (lines : Subspace.External.Schlickewei23) (logs : Separation.External.BLS) :
    ∃ D₀ u v : ℝ, 0 < D₀ ∧ 0 < u ∧ 0 < v ∧
    ∀ D ≥ D₀, ∃ b B K : ℝ, 0 < b ∧ 0 < B ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop, ∀ (Z d t : ℝ) (m : ℕ),
        0 ≤ Z → 0 ≤ d → 0 ≤ t → t ≤ u → m+1+d ≤ v*n →
        let P := sample (short n Z d) D n t
        b*(Band.size n/2^d) ≤ P.card ∧ (P.card:ℝ) ≤ B*(Band.size n/2^d) ∧
        ∀ w : Bits m, |(N m:ℝ)*(portion P n w).card/P.card - 1| ≤ K*err n := by
  obtain ⟨D₀,u,hD,hu,_,hm,hi,_⟩ := records lines logs
  obtain ⟨v,δ,hv,_,h⟩ := hi (1/8) (by norm_num) (by norm_num)
  refine ⟨D₀,u,v,hD,hu,hv,?_⟩
  intro D hd
  obtain ⟨R,hR,H⟩ := h D hd
  obtain ⟨c,C,hc,hC,H'⟩ := hm.2 D hd
  refine ⟨2*c/3,4*C/3,3*R,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [H,H'] with n hn hn'
  intro Z d t m hz hd' ht ht' hp
  have hl := ((hn m t ht ht').1 (short n Z d) (short_valid hz)
    (by rw [short_need hd']; exact hp)).1
  rw [short_price,div_one] at hl
  have hc' := short_count hl (hn' t ht')
  exact ⟨hc'.1,hc'.2,fun w => by rw [mul_assoc]; exact hl.relative le_rfl w⟩

end Starts

end
end Collatz.B2
