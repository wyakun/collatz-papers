module

public import Collatz.Exchange.CompactCut

/-!
# Charging the nonzero carries on the separated interval
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Fourier

variable {s r h e D b : ℕ} {p v α A C : ℝ}
  {x : Bits (2*D)} {J : ℤ → ℝ}

lemma internal {j : ℕ} (hj : j < span D) :
    first D ≤ first D+j ∧ first D+j+1 < D/3 := by
  unfold span at hj
  omega

theorem compact_sum (g : Range p v s r D h e) (hp : α ≤ p) (hs : Distinct α r s)
    (hx : Admissible p D b x) (hA : 0 ≤ A) (hr : C+C*A ≤ (r:ℝ)-1)
    (hd : Code (grid (b+h) e x) (D/3) J C) :
    ∑ k ∈ band (cutoff v s), exp (-((r:ℝ)-1)*J k) ≤ (σ r*s)^(-A)*C := by
  obtain ⟨book,label,cost,hin,he,hc,hl,hu⟩ := hd
  have hh : 0 < σ r*s := by linarith [g.scale]
  refine Moment.separated_block (narrow_band v s) (hs p v hp h e D b g x hx)
    book label cost J hh hA hr (fun k _ => hin k)
    ?_ (fun k _ => hc k) ?_ hu
  · intro k _ l _ hkl j hj
    have ht := (internal hj).2
    exact he k l hkl (first D+j) (by omega)
  intro k _ j hj hj'
  have ht := internal hj
  exact (log_le_log hh (compact_paid g)).trans (hl k _ ht.1 ht.2 hj')

theorem compact_moment (g : Range p v s r D h e) (hp : α ≤ p) (hs : Distinct α r s)
    {β γ : ℝ} (hγ : 0 < γ) (hg : Conditioning.gate p β γ ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 1 ≤ (r:ℝ)) (hb : C+C*A ≤ (r:ℝ)-1)
    (hd : ∃ U : ℤ → Bits (2*D) → ℝ, Discount p β h e D b U C ∧
      ∀ x, Admissible p D b x → Code (grid (b+h) e x) (D/3) (fun k => U k x) C) :
    MomentBound p γ r h e D b (band (cutoff v s))
      (((1+C)/2)^((r:ℝ)-1)*((σ r*s)^(-A)*C)) := by
  obtain ⟨U,h₁,h₂⟩ := hd
  have ht : 0 < σ r*s := by linarith [g.scale]
  exact segment_bound g.bias hγ hg hC (by positivity) hr h₁
    fun x hx => compact_sum g hp hs hx hA hb (h₂ x hx)

end

end Collatz.Exchange
