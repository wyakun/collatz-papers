module

public import Collatz.Precision.Real

/-!
# Relative error after averaging over the excess
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {u v A C ε R B b : ℝ} {s n h p F : ℕ} {d : Law} {P : Schedule → Prop}

lemma Ready.loss_of_width (t : Ready ε u v A C s F R) (he : 0 < ε)
    (hk : Fits v s h p) (hb : B ≤ K h p) :
    B * cutBase ε u ^ s ≤ loss A s := by
  have hc : 0 ≤ cutBase ε u := by unfold cutBase; positivity
  exact (mul_le_mul_of_nonneg_right (hb.trans hk) (pow_nonneg hc _)).trans t.discard

/-- B is the reciprocal of the reference probability for the chosen
test. The estimate includes both laws of the gaps. -/
theorem Ready.average (t : Ready ε u v A C s F R) (he : 0 < ε)
    (hs : 0 < s) (hd : d.Valid ε s) (hk : Fits v s h p)
    (hB : 1 ≤ B) (hb : B ≤ K h p) (hc : 0 ≤ b)
    (hg : ∀ n : ℕ, u*s ≤ n → |B * value hs n P - 1| ≤ b*loss A s) :
    |B * prob hs d P - 1| ≤ (b+1)*loss A s := by
  refine (relative he hs hd t.margin hB (mul_nonneg hc (loss_pos _ hs).le) hg).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (t.loss_of_width he hk hb)

theorem Ready.pair (t : Ready ε u v A C s F R) (he : 0 < ε) (hC : 0 < C)
    (hs : 0 < s) (hd : d.Valid ε s) (hk : Fits v s h p) (a b : ℕ) :
    |(K h p:ℝ) * prob hs d (Canonical s h p a b) - 1| ≤ (C+8)*loss A s := by
  have ht := t.average he hs hd hk (Fits.one h p) le_rfl (by positivity : 0 ≤ C+7)
    (P := Canonical s h p a b) (fun _ hn => t.canonical hs hn hk _ _)
  rwa [show C+7+1 = C+8 by ring] at ht

theorem Ready.actual_pair (t : Ready ε u v A C s F R) (he : 0 < ε) (hC : 0 < C)
    (hs : 0 < s) (hd : d.Valid ε s) (hk : Fits v s h p) (hp : 0 < p)
    (a : ℕ) {b : ℕ} (hb : b%2 = 1) :
    |((K h p:ℝ)/2) * prob hs d (Actual s h p a b) - 1| ≤ (C+8)*loss A s := by
  have ht := t.average he hs hd hk (B := (K h p:ℝ)/2)
    (by linarith [two h hp]) (by linarith [K_real h p]) (by positivity : 0 ≤ C+7)
    (P := Actual s h p a b) (fun _ hn => t.actual hs hn hk hp a hb)
  rwa [show C+7+1 = C+8 by ring] at ht

end

end Collatz.Precision
