module

public import Collatz.GapLaw.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The product formula for arbitrary events in geometric waiting times
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

abbrev Rows (s : ℕ) := Σ n : ℕ, ↥(words s (s+n))

variable {s : ℕ} {μ : ℝ}

def combine (s : ℕ) : Rows s ≃ Outcome s where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def pay (hs : 0 < s) (μ : ℝ) (P : Schedule → Prop) (p : Rows s) :=
  mass μ s p.1 * ((uniform s hs p.1).w p.2.val *
    (if P (schedule (s+p.1) p.2.val) then 1 else 0))

lemma by_total (hs : 0 < s) (μ : ℝ) (P : Schedule → Prop) (n : ℕ) :
    HasSum (fun W : ↥(words s (s+n)) => pay hs μ P ⟨n,W⟩)
      (mass μ s n * value hs n P) := by
  convert hasSum_fintype (fun W : ↥(words s (s+n)) => pay hs μ P ⟨n,W⟩) using 1
  unfold value Sample.prob Sample.mean
  rw [mul_sum]
  exact (sum_subtype (p := fun W => W ∈ words s (s+n)) (words s (s+n)) (fun _ => Iff.rfl) (fun W =>
    mass μ s n * ((uniform s hs n).w W *
      if P (schedule (s+n) W) then 1 else 0)))

theorem regroup (hs : 0 < s) (hm : 1 < μ) (P : Schedule → Prop) :
    HasSum (pay hs μ P) (prob hs (.geometric μ) P) := by
  have hw : (Law.geometric μ).Valid (μ-1) s := show 1+(μ-1) ≤ μ by linarith
  have ha := value_sum (sub_pos.mpr hm) hs hw P
  have hn (p : Rows s) : 0 ≤ pay hs μ P p := by
    refine mul_nonneg (nonneg hm _ _) (mul_nonneg ?_ ?_)
    · exact (uniform s hs p.1).nonneg p.2.val p.2.property
    split <;> norm_num
  have ht := ha.congr_fun (g := fun n => ∑' W, pay hs μ P ⟨n,W⟩)
    (fun n => (by_total hs μ P n).tsum_eq)
  have hu := (summable_sigma_of_nonneg hn).mpr
    ⟨fun n => (by_total hs μ P n).summable,ht.summable⟩
  exact hu.hasSum_iff.mpr (hu.tsum_sigma.trans ht.tsum_eq)

def fromFailures (hs : 0 < s) (z : Fin s → ℕ) := read (encode hs z)

theorem gaps (hs : 0 < s) (z : Fin s → ℕ) (i : Fin s) :
    (fromFailures hs z).gap i = z i + 1 := by
  unfold fromFailures
  rw [← failures_succ,show failures (encode hs z) = z from inverse hs z]

theorem geometric_prob (hs : 0 < s) (hm : 1 < μ) (P : Schedule → Prop) :
    HasSum (fun z : Fin s → ℕ => (∏ i, μ⁻¹ * (1-μ⁻¹)^z i) *
      if P (fromFailures hs z) then 1 else 0) (prob hs (.geometric μ) P) := by
  let e : Rows s ≃ (Fin s → ℕ) := (combine s).trans (Equiv.ofBijective _ (coding hs))
  apply e.hasSum_iff.mp
  refine (regroup hs hm P).congr_fun ?_
  intro p
  have h : encode hs (failures (combine s p)) = combine s p :=
    failures_injective (inverse hs _)
  simp only [Function.comp_apply,show e p = failures (combine s p) from rfl,fromFailures,h,
    ← product hs μ (combine s p),mul_assoc]
  rfl

end

end Collatz.GapLaw
