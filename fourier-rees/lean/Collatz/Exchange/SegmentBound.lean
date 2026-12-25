module

public import Collatz.Exchange.Power

/-!
# A segment moment from decoding and one white cost estimate
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

variable {D b h e r : ℕ} {p β γ C L : ℝ} {J : ℤ → Bits (2*D) → ℝ} {B : Finset ℤ}

theorem segment_bound (hp : Bias p) (hγ : 0 < γ)
    (hg : Conditioning.gate p β γ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hr : 1 ≤ (r:ℝ)) (ht : Discount p β h e D b J C)
    (hb : ∀ x, Admissible p D b x →
      ∑ k ∈ B, exp (-((r:ℝ)-1)*J k x) ≤ L) :
    MomentBound p γ r h e D b B (((1+C)/2)^((r:ℝ)-1)*L) := by
  let f := weight p γ h e D b
  let g := fun k x => f k x * exp (-((r:ℝ)-1)*J k x)
  have hs (x : Bits (2*D)) : ∑ k ∈ B, g k x ≤ L := by
    by_cases hx : Admissible p D b x
    · apply le_trans _ (hb x hx)
      apply sum_le_sum
      intro k _
      exact mul_le_of_le_one_left (exp_pos _).le (weight_unit hγ k x).2
    simpa [g,f,weight,hx] using hL
  have hu (k : ℤ) :
      (E p (f k))^(r:ℝ) ≤ ((1+C)/2)^((r:ℝ)-1)*E p (g k) :=
    penalty hp hr _ (J k) (fun x => (weight_unit hγ k x).1) (weighted hp hg ht k)
  apply (sum_le_sum (s := B) (fun k _ => hu k)).trans
  rw [← mul_sum,← E_sum]
  exact mul_le_mul_of_nonneg_left ((E_mono hp hs).trans_eq (E_const p L)) (by positivity)

lemma MomentBound.mono {L' : ℝ} (h₁ : MomentBound p γ r h e D b B L) (h₂ : L ≤ L') :
    MomentBound p γ r h e D b B L' := le_trans h₁ h₂

end

end Collatz.Exchange
