module

public import Collatz.Moment.Estimate

/-!
# A two-ended estimate in the conditioned law
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

variable {I K : Type*} {C r L : ℝ}

lemma pair_average (x y : ℝ) :
    Real.exp ((x+y)/2) ≤ (Real.exp x + Real.exp y)/2 := by
  have he : Real.exp (x/2)*Real.exp (x/2) = Real.exp x := by
    rw [← Real.exp_add,add_halves]
  have hf : Real.exp (y/2)*Real.exp (y/2) = Real.exp y := by
    rw [← Real.exp_add,add_halves]
  rw [add_div,Real.exp_add]
  nlinarith only [he,hf,sq_nonneg (Real.exp (x/2)-Real.exp (y/2))]

lemma averaged (P : Sample I) (u v : I → ℝ) (hu : P.mean (fun i => Real.exp (u i)) ≤ C)
    (hv : P.mean (fun i => Real.exp (v i)) ≤ C) :
    P.mean (fun i => Real.exp ((u i+v i)/2)) ≤ C := by
  refine (P.mean_mono (g := fun i => (Real.exp (u i)+Real.exp (v i))/2)
    (fun i _ => pair_average _ _)).trans ?_
  rw [Sample.mean_div,Sample.mean_add]
  linarith

theorem two_ends (P : Sample I) (B : Finset K) (z : K → ℝ)
    (x y c d : K → I → ℝ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hz : ∀ k ∈ B, 0 ≤ z k ∧ z k ≤ P.mean (fun i => Real.exp ((x k i+y k i)/2)))
    (hx : ∀ k ∈ B, ∀ i ∈ P.labels, x k i + y k i ≤ 0)
    (hl : ∀ k ∈ B, P.mean (fun i => Real.exp (x k i + c k i)) ≤ C)
    (hu : ∀ k ∈ B, P.mean (fun i => Real.exp (y k i + d k i)) ≤ C)
    (hcodes : ∀ i ∈ P.labels,
      ∑ k ∈ B, Real.exp (-((r-1)/2)*(c k i + d k i)) ≤ L) :
    ∑ k ∈ B, z k^r ≤ C^(r-1)*L := by
  apply sum_moment P B z (fun k i => Real.exp ((x k i+y k i)/2))
    (fun k i => (c k i+d k i)/2) hr hC hz
  · intro k hk i hi
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [hx k hk i hi])⟩
  · intro k hk
    have e := averaged P _ _ (hl k hk) (hu k hk)
    refine le_trans (le_of_eq ?_) e
    congr 1
    ext i
    rw [← Real.exp_add]
    congr 1
    ring
  intro i hi
  refine le_trans (le_of_eq ?_) (hcodes i hi)
  exact sum_congr rfl fun k _ => by congr 1; ring

end

end Collatz.Moment
