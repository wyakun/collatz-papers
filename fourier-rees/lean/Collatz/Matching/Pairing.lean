module

public import Collatz.Matching.Raw
public import Collatz.Rees.RawBound

/-!
# Three character bounds for fixed count, including translated frequencies
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) {J : Finset ℕ} {δ : ℝ}

/-- A positive quantity, before summing over frequencies. -/
def charge {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) (J : Finset ℕ)
    (f : ℕ → ℕ → ℝ) (δ γ : ℝ) :=
  (sample hs ht).mean (fun W => Real.exp (-γ * hits J (success f δ W)))

lemma charge_nonneg (J : Finset ℕ) (f : ℕ → ℕ → ℝ) (δ γ : ℝ) :
    0 ≤ charge hs ht J f δ γ := by
  unfold charge Sample.mean
  apply sum_nonneg
  intro W hw
  exact mul_nonneg ((sample hs ht).nonneg W hw) (Real.exp_pos _).le

theorem right_bound (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (h p : ℕ) (k : ℤ) :
    ‖(sample hs ht).transform (signal (schedule S) s h p) k‖ ≤
      charge hs ht J (right S h p k) δ (rate δ) :=
  (formulaY s S h p k).bound hs ht hm hd hu

theorem left_bound (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (h p : ℕ) (k : ℤ) :
    ‖(sample hs ht).transform (fun W => (schedule S W).X s h p) k‖ ≤
      charge hs ht J (left S h p k) δ (rate δ) :=
  (formulaX s S h p k).bound hs ht hm hd hu

theorem raw_direct (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (h p a b : ℕ) :
    ‖(sample hs ht).coefficient (raw s S h p a b)‖ ≤
      charge hs ht J (increment s S h p a b) δ (rate δ) :=
  (formulaRaw s S h p a b).bound hs ht hm hd hu

theorem raw_large (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    {h p a b : ℕ} {r d : ℤ} {R : ℕ} (hr : 0 < r) (hr' : r ≤ R)
    (he : ∃ z : ℤ, (r:ℝ)*frequency S s h p a b = (d:ℝ)/K h p + z)
    (hc : |(d:ℝ)/K h p| ≤ δ) :
    ‖(sample hs ht).coefficient (raw s S h p a b)‖ ≤
      charge hs ht J (right S h p d) δ (rate (δ/(2*R))) := by
  have hr₁ : (0:ℝ) < r := by exact_mod_cast hr
  have hr₂ : (r:ℝ) ≤ R := by exact_mod_cast hr'
  have hr₃ : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hp : 0 < (R:ℝ) := by linarith
  have hl : δ/(2*R) ≤ δ/(2*r) := div_le_div_of_nonneg_left hd.le (by positivity)
    (by linarith)
  have hu' : δ/(2*R) < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  apply (formulaRaw s S h p a b).selected hs ht hm (by positivity) hu'
  intro W hw j hj hh k
  exact hl.trans_lt (raw_success hw (hm.1 j hj) hr he hc hh k)

end

end Collatz.Matching
