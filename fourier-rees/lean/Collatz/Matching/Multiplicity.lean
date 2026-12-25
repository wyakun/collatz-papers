module

public import Collatz.Matching.Branches
public import Mathlib.Tactic.Choose

/-!
# Summing over the preimages of the selected multiple
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {s S h p R : ℕ}

theorem multiplicity (A : Finset Index) (ha : A ⊆ rect (M h) (N p))
    (L : Finset ℤ) (f : Index → ℝ) (g : ℤ → ℝ)
    (hg : ∀ d ∈ L, 0 ≤ g d)
    (hx : ∀ i ∈ A, ∃ r : ℕ, ∃ d : ℤ, 0 < r ∧ r ≤ R ∧ d ∈ L ∧
      Multiple (freq S s h p i) (K h p) r d ∧ f i ≤ g d) :
    ∑ i ∈ A, f i ≤ (((R+1)*R/2:ℕ):ℝ) * ∑ d ∈ L, g d := by
  choose! r d hr hr' hd hm he using hx
  let e (i : Index) : ℤ × (Σ _ : ℕ, ℕ) :=
    (d i,⟨r i,branch (freq S s h p i) (r i)⟩)
  let B := L ×ˢ triangle R
  have hin (i : Index) (hi : i ∈ A) : e i ∈ B := by
    apply mem_product.mpr
    exact ⟨hd i hi,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hr' i hi)),
      mem_range.mpr (branch_lt (hr i hi) _)⟩⟩
  have inj : Set.InjOn e A := by
    intro i hi j hj hij
    have h₁ : d i = d j := congrArg Prod.fst hij
    have h₂ := hm i hi
    rw [h₁] at h₂
    exact freq_inj (ha hi) (ha hj)
      (branch_unique (hr i hi) h₂ (hm j hj) (congrArg Prod.snd hij))
  trans ∑ a ∈ B, g a.1
  · apply sum_le_sum_of_injOn e inj _ (fun i hi => he i hi)
      (fun a ha _ => hg a.1 (mem_product.mp ha).1)
    exact image_subset_iff.mpr hin
  rw [show B = L ×ˢ triangle R from rfl,sum_product,mul_sum]
  exact le_of_eq (sum_congr rfl fun d _ => by simp only [sum_const,triangle_size,nsmul_eq_mul])

end

end Collatz.Matching
