module

public import Weights.Adic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Binary radii, exact diameters of cylinders, and arbitrary small-diameter covers. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Metric MeasureTheory
open scoped ENNReal

def sizeAt (n : ℕ) := ENNReal.ofReal (rad n)

def patch {n : ℕ} (w : Bits n) := address '' cyl w

lemma sizeAt_pos (n : ℕ) : 0 < sizeAt n := ENNReal.ofReal_pos.mpr (rad_pos n)
lemma sizeAt_anti : Antitone sizeAt := fun _ _ h => ENNReal.ofReal_le_ofReal (rad_anti h)
lemma sizeAt_limit : Tendsto sizeAt atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal rad_limit
  rw [ENNReal.ofReal_zero] at h
  exact h

lemma rad_strict : StrictAnti rad :=
  pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)

lemma sizeAt_strict : StrictAnti sizeAt := fun _ _ h =>
  (ENNReal.ofReal_lt_ofReal_iff (rad_pos _)).mpr (rad_strict h)

lemma patch_ball (z : Ω) (n : ℕ) :
    patch (takeBits n z) = closedBall (address z) (rad n) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (address_dist y z n).mpr hy
  intro h
  exact ⟨parity x,(address_dist _ _ _).mp (by rw [address_parity]; exact h),address_parity x⟩

lemma patch_nat (x n : ℕ) :
    patch (bits x n) = closedBall (x : Two) (rad n) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (address_nat z x n).mpr hz
  intro h
  exact ⟨parity y,(address_nat _ _ _).mp (by rw [address_parity]; exact h),address_parity y⟩

lemma ball_diameter (x : Two) (n : ℕ) : ediam (closedBall x (rad n)) = sizeAt n := by
  apply le_antisymm
  · apply ediam_le
    intro a ha b hb
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (ultra (mem_closedBall.mp ha) (by rw [dist_comm]; exact hb))
  have he : dist (x+2^n) x = rad n := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_pow]
    simpa only [Nat.cast_ofNat,rad] using congrArg (fun a : ℝ => a^n) (PadicInt.norm_p (p := 2))
  have hu := (ediam_le_iff.mp (le_refl (ediam (closedBall x (rad n))))) (x+2^n)
    (mem_closedBall.mpr he.le) x (mem_closedBall_self (rad_pos _).le)
  rwa [edist_dist,he] at hu

lemma patch_diameter {n : ℕ} (w : Bits n) : ediam (patch w) = sizeAt n := by
  rw [← extend_take w,patch_ball,ball_diameter]

lemma dist_step (x y : Two) (n : ℕ) : dist x y < rad n ↔ dist x y ≤ rad (n+1) := by
  simp only [dist_eq_norm]
  have he := (x-y).norm_lt_pow_iff_norm_le_pow_sub_one (-(n:ℤ))
  rw [show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega] at he
  simpa only [rad,zpow_neg,zpow_natCast,Nat.cast_ofNat,inv_pow] using he

lemma diameter_scale {s : Set Two} (h : 0 < ediam s) (hu : ediam s ≤ 1) :
    ∃ n, ediam s = sizeAt n := by
  have hf : ediam s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  have hp : 0 < (ediam s).toReal := ENNReal.toReal_pos h.ne' hf
  have he : (ediam s).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hp he (by norm_num : (0:ℝ)<2⁻¹) (by norm_num)
  have hl : sizeAt (n+1) < ediam s := by
    simpa only [sizeAt,rad,ENNReal.ofReal_toReal hf] using (ENNReal.ofReal_lt_ofReal_iff hp).mpr h₁
  have hh : ediam s ≤ sizeAt n := by
    simpa only [sizeAt,rad,ENNReal.ofReal_toReal hf] using ENNReal.ofReal_le_ofReal h₂
  refine ⟨n,hh.antisymm (le_of_not_gt fun ht => hl.not_ge ?_)⟩
  apply ediam_le
  intro a ha b hb
  have hx := (ediam_le_iff.mp (le_refl (ediam s)) a ha b hb).trans_lt ht
  rw [edist_dist] at hx ⊢
  exact ENNReal.ofReal_le_ofReal ((dist_step _ _ _).mp
    ((ENNReal.ofReal_lt_ofReal_iff (rad_pos _)).mp hx))

end
end Collatz.Weights
