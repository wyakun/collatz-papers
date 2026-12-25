module

public import Collatz.Fourier.Scale

/-!
# Finite smoothing after arbitrary rotations

The two coordinates are reduced using the very same integer. Consequently
a point near the cut of the circle cannot create a displacement of size one.
The estimate places no restriction on the Fourier sum of an individual law.
-/

@[expose] public section

namespace Collatz.Fourier.Sample

open Finset

noncomputable section

variable {ι : Type*} (P : Sample ι) (y : ι → ℝ)

theorem integer_shift (F : ℕ) (z : ι → ℤ) :
    P.error (fun i => y i + (z i:ℝ)) F = P.error y F := by
  apply sum_congr rfl
  intro k _
  congr 1
  unfold transform
  apply sum_congr rfl
  intro i _
  rw [mul_add,← Int.cast_mul,phase_shift]

def rotate (x u : ℝ) := x + u - ⌊x+u⌋

lemma rotate_bounds (x u : ℝ) : 0 ≤ rotate x u ∧ rotate x u ≤ 1 := by
  unfold rotate
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (x+u)]⟩

/-- The discrepancy estimate, with an arbitrary translation and an arbitrary
integer cut. The sigma term has not been replaced by a constant. -/
theorem translated (F : ℕ) {R : ℝ} (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ))
    (x : ι → ℝ) (hx : ∀ i ∈ P.labels, |y i - x i| ≤ 1/R)
    (u a w : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) (hb : a+w ≤ 1)
    (p : ι → Prop)
    (hin : ∀ i ∈ P.labels, a < rotate (x i) u → rotate (x i) u < a+w → p i)
    (hout : ∀ i ∈ P.labels, p i → a ≤ rotate (x i) u ∧ rotate (x i) u ≤ a+w) :
    |P.prob p - w| ≤ w * P.error y F + 6 * (1/R) * (1 + P.error y F) := by
  have hp : 0 < R := by linarith
  have hf : 0 < F := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < R^3) hF
  let z (i : ι) : ℤ := -⌊x i+u⌋
  let y' (i : ι) := (y i + u) + (z i:ℝ)
  have herr : P.error y' F = P.error y F :=
    (P.integer_shift (fun i => y i+u) F z).trans (P.error_shift y u F)
  have hxy (i : ι) (hi : i ∈ P.labels) : 0 ≤ rotate (x i) u ∧ rotate (x i) u ≤ 1 ∧
      |y' i - rotate (x i) u| ≤ 1/R := by
    refine ⟨(rotate_bounds _ _).1,(rotate_bounds _ _).2,?_⟩
    rw [show y' i - rotate (x i) u = y i - x i by unfold y' z rotate; rw [Int.cast_neg]; ring]
    exact hx i hi
  have hv := P.discrepancy y' p hf (one_div_pos.mpr hp) (by positivity : 0 ≤ 1/R)
    ha hw hb _ hxy hin hout
  rw [herr] at hv
  have he := P.error_nonneg y F
  obtain ⟨h₁,h₂⟩ := scaled_loss hR hF
  have hm := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1 + P.error y F by positivity)
  have hz := mul_nonneg (one_div_pos.mpr hp).le he
  linarith only [hv,hm,h₂,hz]

end

end Collatz.Fourier.Sample
