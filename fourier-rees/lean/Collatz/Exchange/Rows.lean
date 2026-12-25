module

public import Collatz.Exchange.Price

/-!
# One deterministic selection for every precision
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Fourier GapLaw Precision Matching

/-- The same matching works for every pair of precisions in the band. -/
def AllRows (u γ A v C : ℝ) (r s : ℕ) :=
  ∀ n p, Row p n s → p ≤ 1-u → ∀ (hs : 0 < s) (ht : s ≤ n+1),
    ∀ h l, Fits v s h l →
      positive hs ht (selection n r (piece n)) h l (cutoff v s) δ γ ≤ C * loss A s

theorem rows (ext : Subspace.External.Schlickewei23) (dense : Compact)
    (sparse : Sparse) {u γ A : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hA : 0 < A) :
    ∃ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, AllRows u γ A (width r) C r s := by
  obtain ⟨r,L,hr,hL,hm⟩ := segment_moments ext dense sparse hu hγ
    (show 0 ≤ A+2 by positivity)
  refine ⟨r,4*(2*L+16*r),by positivity,?_⟩
  have ht : Tendsto (fun s : ℕ => σ r * (s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (σ_pos r)
  filter_upwards [hm,price_bound r A hL,ht.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2*2^(r+1))] with s hseg hprice hl hs
  intro n p hw hp _ _ h l hk
  apply le_trans _ hprice
  apply positive_bound hw hs hr hγ
  intro i hi b _
  exact hseg _ _ hp _ _ _ (limits hw hs hl (width_le _) hk hi) b

end

end Collatz.Exchange
