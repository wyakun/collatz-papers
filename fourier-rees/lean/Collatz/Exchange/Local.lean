module

public import Collatz.Exchange.Order

/-!
# One order for arbitrarily sparse or compact densities
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Conditioning

/-- The common order is chosen from the two scalar estimates before
any lower bound on s or any upper bound on the width is imposed. -/
theorem segment_moments (ext : Subspace.External.Schlickewei23) (dense : Compact)
    (sparse : Sparse) {u γ A : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hA : 0 ≤ A) :
    ∃ r : ℕ, ∃ L : ℝ, 0 < r ∧ 0 < L ∧ Segments u γ A r L := by
  let β := 1-exp (-2*γ)
  have hβ : 0 < β := factor_pos hγ
  obtain ⟨α,a,C,hα,ha,hC,hs⟩ := sparse β hβ
  let d := min α (min (1/2000) u)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM,hm⟩ := dense d (2*d*d*β) hd (by positivity)
  obtain ⟨r,hr,hrm,hrc⟩ := large_order A M ha
  let P := coefficient A M M r
  let Q := coefficient A C 2 r
  have hP : 0 < P := coefficient_pos (by linarith : 0 ≤ M) (by linarith : 0 < M) _ _
  have hQ : 0 < Q := coefficient_pos (by linarith : 0 ≤ C) two_pos _ _
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  refine ⟨r,P+Q,hr',add_pos hP hQ,?_⟩
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp hm
  filter_upwards [compact_separation ext hd r,eventually_long r D₀,
    eventually_gt_atTop 0] with s hd' hd₀ hs'
  intro p v hp h e D g b
  have hl := (GapLaw.loss_pos A hs').le
  rcases lt_or_ge p d with ht|ht
  · have hv := (le_min_iff.mp ht.le)
    have hi := (le_min_iff.mp hv.2).1
    have hg := gate_sparse hγ g.bias.1 (by linarith only [hi]) (le_refl β)
    have hh := hs p g.bias.1 hv.1 h e D b (by linarith [g.large])
    apply (sparse_moment g hi hA ha hr hrc (by linarith) hγ hg hh).mono
    rw [price_factor]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP.le) hl
  have hb : p ≤ 1-d := by
    have hdu : d ≤ u := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hg := gate_compact hγ hd ht hb
  have hh := hD₀ D (hd₀ p v D h e g) p ht hb h e b
  apply (compact_moment g ht hd' hγ hg hA (by linarith) hr hrm hh).mono
  rw [price_factor]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ.le) hl

end

end Collatz.Exchange
