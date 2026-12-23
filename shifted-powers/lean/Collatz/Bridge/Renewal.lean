module

public import Collatz.Bridge.Levels

/-!
# Renewal sums at moving heights

The same tail controls every endpoint in a bounded strip,
including arguments approaching a discontinuity.
-/

@[expose] public section

namespace Collatz.Bridge

open Rates Finset Filter
open scoped Topology

noncomputable section

variable {I : Type*} {F : Filter I}

lemma small_of_abs {f g : I → ℝ} (hg : Tendsto g F (𝓝 0))
    (h : ∀ᶠ i in F, |f i| ≤ g i) : Tendsto f F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => abs_nonneg _) h

lemma mul_bounded {f g : I → ℝ} {C : ℝ} (hf : Tendsto f F (𝓝 0))
    (h : ∀ᶠ i in F, |g i| ≤ C) :
    Tendsto (fun i => f i * g i) F (𝓝 0) := by
  have ht := hf.abs.mul_const C
  rw [abs_zero,zero_mul] at ht
  apply small_of_abs ht
  filter_upwards [h] with i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

lemma moving_scale {f g s : I → ℝ} {C r : ℝ} (hs : Tendsto s F (𝓝 r))
    (hf : Tendsto (fun i => f i - g i) F (𝓝 0))
    (h : ∀ᶠ i in F, |g i| ≤ C) :
    Tendsto (fun i => s i * f i - r * g i) F (𝓝 0) := by
  have he := hs.sub (tendsto_const_nhds (x := r))
  rw [sub_self] at he
  have ht := (hs.mul hf).add (mul_bounded he h)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun _ => by dsimp; ring

lemma small_sum {f g : I → ℝ} (hf : Tendsto f F (𝓝 0)) (hg : Tendsto g F (𝓝 0)) :
    Tendsto (fun i => f i + g i) F (𝓝 0) := by simpa using hf.add hg

def totalCost (q A : ℝ) := stripCost q A * ∑' j, decay j

lemma total_nonneg {q A : ℝ} (hq : Bias q) (ha : 0 ≤ A) : 0 ≤ totalCost q A :=
  mul_nonneg (strip_pos hq ha).le (tsum_nonneg fun _ => (decay_pos _).le)

namespace Line

variable {D : Line} {A x : ℝ}

def partialU (D : Line) (k : ℕ) (x : ℝ) := ∑ j ∈ range k, D.part x j

lemma partial_nonneg (hD : D.Regular) (k : ℕ) (x : ℝ) : 0 ≤ D.partialU k x :=
  sum_nonneg fun j _ => part_nonneg hD x j

lemma partial_le (hD : D.Regular) (k : ℕ) (x : ℝ) : D.partialU k x ≤ D.U x :=
  (part_sum hD x).sum_le_tsum (range k) (fun _ _ => part_nonneg hD _ _)

lemma partial_bound (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (k : ℕ) :
    D.partialU k x ≤ totalCost D.q A :=
  (partial_le hD _ _).trans (U_bound hD ha hx)

lemma partial_error (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (k : ℕ) :
    |D.partialU k x - D.U x| ≤ stripCost D.q A * ∑' j, decay (j+k) := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (partial_le hD k x))]
  unfold partialU U
  rw [← (part_sum hD x).sum_add_tsum_nat_add k,add_sub_cancel_left,← tsum_mul_left]
  exact ((summable_nat_add_iff k).mpr (part_sum hD x)).tsum_le_tsum
    (fun _ => part_le hD ha hx _) (((summable_nat_add_iff k).mpr decay_sum).mul_left _)

theorem renewal_tail (hD : D.Regular) (ha : 0 ≤ A) {k : I → ℕ} {x : I → ℝ}
    (hk : Tendsto k F atTop) (hx : ∀ᶠ i in F, x i ≤ A) :
    Tendsto (fun i => D.partialU (k i) (x i) - D.U (x i)) F (𝓝 0) := by
  have ht := ((tendsto_sum_nat_add decay).comp hk).const_mul (stripCost D.q A)
  rw [mul_zero] at ht
  exact small_of_abs ht (hx.mono fun i hi => partial_error hD ha hi (k i))

end Line

end

end Collatz.Bridge
