module

public import Collatz.Fourier.Discrepancy

/-!
# A usable scale for relative precision
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

variable {F : ℕ} {R : ℝ}

lemma scaled_loss (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) :
    1 / (F:ℝ) ≤ 1/R ∧ loss F (1/R) ≤ 1/R := by
  have hp : 0 < R := by linarith
  have hl : R ≤ R^3 := by simpa using pow_le_pow_right₀ hR (by decide : 1 ≤ 3)
  have hf := hp.trans_le (hl.trans hF)
  refine ⟨one_div_le_one_div_of_le hp (hl.trans hF),?_⟩
  unfold loss
  apply one_div_le_one_div_of_le hp
  field_simp
  linarith

namespace Sample

variable {I : Type*} (P : Sample I) (y : I → ℝ) (p : I → Prop)
    {a u d : ℝ}

theorem interval_bound (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error y F ≤ 1)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : a+u ≤ 1)
    (x : I → ℝ) (hx : ∀ i ∈ P.labels, 0 ≤ x i ∧ x i ≤ 1 ∧ |y i - x i| ≤ d)
    (hin : ∀ i ∈ P.labels, a < x i → x i < a+u → p i)
    (hout : ∀ i ∈ P.labels, p i → a ≤ x i ∧ x i ≤ a+u) :
    |P.prob p - u| ≤ u*P.error y F + 4*d + 7/R := by
  have hp : 0 < R := by linarith
  have hf : 0 < F := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < R^3) hF
  refine (P.discrepancy y p hf (one_div_pos.mpr hp) hd ha hu hb x hx hin hout).trans ?_
  have h := scaled_loss hR hF
  have h' := mul_le_mul_of_nonneg_left (add_le_add_right he 1)
    (by positivity : 0 ≤ 2*(d+1/R)+1/F)
  rw [show 7/R = 7*(1/R) by ring]
  linarith [h.1,h.2]

end Sample

end

end Collatz.Fourier
