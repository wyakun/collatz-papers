module

public import Collatz.Moment.Codes

/-!
# The product bound for two record sums
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

variable {D E T : Type*}

lemma product_weight (A : Finset D) (B : Finset E) (H : Finset T)
    (x : D → ℝ) (y : E → ℝ) (μ : ℝ) :
    (∑ t ∈ A ×ˢ B ×ˢ H, Real.exp (-μ*(x t.1 + y t.2.1))) =
      H.card * ((∑ a ∈ A, Real.exp (-μ*x a)) * ∑ b ∈ B, Real.exp (-μ*y b)) := by
  rw [sum_product]
  simp only [sum_product,sum_const,nsmul_eq_mul,mul_add,Real.exp_add]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]

namespace Cuts

variable (G : Cuts) {h n : ℕ} {μ : ℝ}

/-- The estimate uses a product of two record sums without assuming
that the costs assigned to a frequency by the two ends are independent. -/
theorem records [DecidableEq D] [DecidableEq E] (hh : h ≤ n) (d : ℕ → D) (e : ℕ → E)
    (hd : ∀ k < G.A 0, ∀ l < G.A 0, d k = d l →
      ∀ j < h, G.forward k j = G.forward l j)
    (he : ∀ k < G.A 0, ∀ l < G.A 0, e k = e l →
      ∀ j, h ≤ j → j < n → G.backward k j = G.backward l j)
    (x : D → ℝ) (y : E → ℝ) (μ : ℝ) :
    ∑ k ∈ range (G.A 0), Real.exp (-μ*(x (d k)+y (e k))) ≤
      ((G.U*G.A n*G.V:ℕ):ℝ) *
        ((∑ a ∈ (range (G.A 0)).image d, Real.exp (-μ*x a)) *
          ∑ b ∈ (range (G.A 0)).image e, Real.exp (-μ*y b)) := by
  classical
  rw [← G.extra_card n,← product_weight]
  let I := range (G.A 0)
  let T := (I.image d) ×ˢ (I.image e) ×ˢ (G.extra n)
  have hh' (k : ℕ) (hk : k ∈ I) : G.key h n d e k ∈ T :=
    mem_product.mpr ⟨mem_image_of_mem d hk,
      mem_product.mpr ⟨mem_image_of_mem e hk,G.label_mem h n k⟩⟩
  apply code_sum (μ := μ) I T (G.key h n d e) (fun k => x (d k) + y (e k))
    (fun t => x t.1 + y t.2.1) hh' (G.key_inj h n hh d e hd he) (fun _ _ => rfl)
  exact le_rfl

end Cuts

end

end Collatz.Moment
