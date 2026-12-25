module

public import Collatz.Exchange.Coordinates

/-!
# Using the conditional bounds on individual fibres

Extend a coordinate by Y outside the tested fibre. The error supplied
by Corollary 6.9 then works on the fibre without any further hypothesis.
The exceptional-mass estimate also applies to the padded law of 6.10.
-/

@[expose] public section

namespace Collatz.Exchange.BlockLaw

open Finset Filter Fourier Rees Matching GapLaw Precision Real
open Matching.Fibres

noncomputable section

variable {d s h p : ℕ} {ε B A C u v e : ℝ}

/-- Local form of the interval bound. The event is tested on P only. -/
theorem Windows.on_support {P : Sample Word} (hw : Windows P d s h p v e)
    (x : Word → ℝ)
    (hx : ∀ W ∈ P.labels, |signal (schedule d) s h p W - x W| ≤ 1/(N s:ℝ))
    (a w r : ℝ) (ha : 0 ≤ a) (hl : 1/radius v d ≤ w) (hu : a+w ≤ 1)
    (D : Word → Prop)
    (hi : ∀ W ∈ P.labels, a < Sample.rotate (x W) r → Sample.rotate (x W) r < a+w → D W)
    (ho : ∀ W ∈ P.labels, D W → a ≤ Sample.rotate (x W) r ∧ Sample.rotate (x W) r ≤ a+w) :
    |P.prob D - w| ≤ w * e := by
  let y := fun W => if W ∈ P.labels then x W else signal (schedule d) s h p W
  have hy : Near d s h p y := by
    intro W _
    by_cases hW : W ∈ P.labels
    · simpa only [y,ite_eq_left hW] using hx W hW
    simp only [y,ite_eq_right hW,sub_self,abs_zero]
    positivity
  apply hw y hy a w r ha hl hu D
  · intro W hW
    simpa only [y,ite_eq_left hW] using hi W hW
  intro W hW
  simpa only [y,ite_eq_left hW] using ho W hW

/-- The exceptional mass has the same half-exponent as the threshold.
The size d in the estimate may differ from the padded word length n. -/
theorem exceptional_mass {α : Type*} [DecidableEq α] {n : ℕ} {g : Word → α}
    {err : Cell s n g → ℝ} (hd : 0 < d) (hn : ∀ t, 0 ≤ err t)
    (hmean : (∑ t, mass g t * err t) ≤ C * GapLaw.loss A d) :
    (∑ t with GapLaw.loss (A/2) d < err t, mass g t) ≤ C * GapLaw.loss (A/2) d := by
  have hL := loss_pos (A/2) hd
  have he : GapLaw.loss (A/2) d * GapLaw.loss (A/2) d = GapLaw.loss A d := by
    unfold GapLaw.loss
    rw [div_mul_div_comm,one_mul,← Real.rpow_add (by positivity : (0:ℝ) < d),
      add_halves]
  apply le_of_mul_le_mul_right _ hL
  rw [mul_assoc,he,sum_mul]
  refine le_trans ?_ hmean
  refine (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
    (mem_filter.mp ht).2.le (mass_nonneg g t)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun t _ _ => mul_nonneg (mass_nonneg g t) (hn t)

end

end Collatz.Exchange.BlockLaw
