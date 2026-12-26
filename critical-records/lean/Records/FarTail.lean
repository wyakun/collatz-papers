module

public import Records.BandMass
public import Records.PlungeScale

/-! A uniform power bound above a polynomial threshold, with no additive exception for the cell. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees
open GapLaw (radius)
variable {α K : ℝ}

theorem large_range (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ c δ P C : ℝ, 0 < c ∧ 0 < δ ∧ 0 < P ∧ 0 < C ∧ ∀ D : ℝ, 0 ≤ D →
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ Band.slots D n, ∀ cs : List Cut, Windows α K n S cs →
      1/radius c n ≤ volume cs → ∀ (o : Sides) (U : ℝ), P*log n ≤ U →
      prob slope (large o cs n (exp U) (S := S)) ≤
        C*volume cs*db n*exp (-δ*U) := by
  obtain ⟨c,hc,ht⟩ := local_linear lines logs (by positivity : 0 < α/4) hK
  obtain ⟨C,κ,hC,hκ,hd⟩ := deep_survival (by norm_num : (0:ℝ)<1/4)
  let L := ⌈48/α⌉₊
  let r := ⌈3/α⌉₊
  have hl : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hp := scale_pos hl
  let σ := κ * scaleSlope L
  have hσ : 0 < σ := mul_pos hκ hp
  let P := max 4 (8/σ)
  have hP : 0 < P := lt_max_of_lt_left (by norm_num)
  refine ⟨c,σ/2,P,400*3^r*C,hc,by positivity,hP,by positivity,?_⟩
  intro D hD
  filter_upwards [ht,Scale.clocks hα hu,Band.slots_large hD,
    Scale.x_large (log 3 + log 3*(D+L)),eventually_gt_atTop 0] with n h hcl hs hx hn
  intro S hS cs hw hv o U hU
  obtain ⟨hs₁,hs₂⟩ := hs _ hS
  obtain ⟨hnum,_⟩ := hw.layout hα hn hcl.fit hcl.start (hcl.space.trans hs₁)
  have hr : cs.length ≤ r := Scale.number hα hn hnum hs₂
  have hx' := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have he := threshold hn hl hs₂ hx
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hx').trans hU)
  have H : 16 ≤ α*n := by
    have h₁ : (1:ℝ) ≤ ⌊α*n/100⌋₊ := by exact_mod_cast hcl.positive
    linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ α*n/100)]
  have hm : (⌊α*n/8⌋₊:ℝ) ≤ α*n/4 :=
    (Nat.floor_le (by positivity)).trans (by linarith)
  have hU' : 0 ≤ U := (mul_nonneg hP.le hx').trans hU
  apply (plunge_cost h hd o hα hn hS hm (block_length hα hs₂ H)
    hw hv (mul_nonneg hp.le hU') he).trans
  apply absorb_plunge hn hs₂ hC ((div_pos one_pos (GapLaw.radius_pos _ _)).le.trans hv) hr
  rw [neg_mul κ]
  exact power_budget hn hσ (le_max_right _ _) hU le_rfl

end Tails

end
end Collatz.B2
