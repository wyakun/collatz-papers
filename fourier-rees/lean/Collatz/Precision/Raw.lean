module

public import Collatz.Precision.Absolute
public import Collatz.Opportunities.Decay

/-!
# An absolute character bound and relative probabilities for the unreduced pair
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s h p : ℕ} {u ε A C : ℝ} {d : Law}

theorem raw_transfer (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hu : Margin ε u) (hC : 0 ≤ C)
    (ht : ∀ n : ℕ, u*s ≤ n → localSum hs n h p ≤ C) :
    sigma hs d h p ≤ C + (K h p:ℝ)*cutBase ε u ^ s ∧ ∀ a b,
      |(K h p:ℝ)*prob hs d (Raw s h p a b)-1| ≤ C + (K h p:ℝ)*cutBase ε u ^ s := by
  constructor
  · exact (sigma_bound he hs hd h p).trans
      (mixture he hs hd hu (K_real h p).le hC
        (fun _ => sum_nonneg (fun _ _ => norm_nonneg _))
        (fun n => local_bound hs n h p) ht)
  intro a b
  apply relative he hs hd hu (Fits.one h p) hC
  intro n hn
  exact (Rees.raw_bound (GapLaw.uniform s hs n) (schedule (s+n)) s h p a b).trans (ht n hn)

/-- A single choice of width and error constant works with both
sampling laws and all the unreduced tests. -/
theorem unreduced (he : 0 < ε) (ha : 0 < A) (hx : Exchange) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → sigma hs d h p ≤ C*loss A s ∧ ∀ a b,
          |(K h p:ℝ)*prob hs d (Raw s h p a b)-1| ≤ C*loss A s := by
  obtain ⟨u,hu⟩ := margin_exists he
  obtain ⟨w,C,hw,hC,ht⟩ := hx u A rawRate hu.pos ha rawRate_pos
  obtain ⟨U,hU,hb'⟩ := Opportunities.from_exchange hx u A hu.pos ha
  obtain ⟨v,hv,_,hvu,hvw⟩ := shrink hu.pos hw
  have := D_pos
  refine ⟨v,D₀*(U+C)+1,hv,by positivity,?_⟩
  filter_upwards [ht,hb',absorbed he hu hvu A] with s ht' hb'' h₁ hs d hd h p hk
  have hc : 0 ≤ cutBase ε u := by unfold cutBase; positivity
  have hl := (mul_le_mul_of_nonneg_right hk (pow_nonneg hc _)).trans h₁
  have hy := loss_pos A hs
  have H := raw_transfer (h := h) (p := p) he hs hd hu
    (by positivity : 0 ≤ D₀*(U+C)*loss A s)
    (fun n hn => absolute_sum hs (hk.mono (show v ≤ w by linarith)) hU.le
      (ht' hs n hn h p (hk.mono (by linarith))) (hb'' hs n hn h p))
  rw [add_mul,one_mul]
  exact ⟨H.1.trans (add_le_add le_rfl hl),fun a b => (H.2 a b).trans (add_le_add le_rfl hl)⟩

end

end Collatz.Precision
