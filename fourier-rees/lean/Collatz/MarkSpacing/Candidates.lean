module

public import Collatz.MarkSpacing.Jumps

/-!
# The height strip and the drift at one candidate
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {p z : ℝ} {n : ℕ} {P R : Point}
namespace Good

lemma amplitude (h : Good p z n P) :
    δ ≤ amp z P ∧ |amp z P| ≤ 3*δ := by
  have h1 : 1 ≤ exp (value P-z) := one_le_exp_iff.mpr (by linarith only [h.above])
  have h2 : exp (value P-z) ≤ 3 :=
    (exp_le_exp.mpr (show value P-z ≤ log 3 from sub_le_iff_le_add'.mpr h.over)).trans_eq
      (exp_log (by norm_num))
  have := Precision.δ_pos
  rw [amp,abs_of_pos (by positivity)]
  constructor <;> nlinarith

lemma strip (h : Good p z n P) :
    z-B*width n < Barrier.drift A B p*P.1 ∧
    Barrier.drift A B p*P.1 ≤ z+B+B*width n := by
  have hs := abs_le.mp h.typical
  have h1 := h.above
  have h2 := h.over
  unfold value at h1 h2
  unfold Barrier.drift
  constructor <;> linarith only [h1,h2,mul_le_mul_of_nonneg_left hs.1 B_pos.le,
    mul_le_mul_of_nonneg_left hs.2 B_pos.le]

lemma scaled_drift (h : Good p z n P) (hz : 0 ≤ z) :
    -(B * v n) ≤ Barrier.drift A B p * depth n := by
  have hd : (0:ℝ) < depth n := by exact_mod_cast depth_pos n
  rcases le_total 0 (Barrier.drift A B p) with hv|hv
  · have := B_pos
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hl : (depth n:ℝ)^2 ≤ P.1 := by exact_mod_cast h.lo
  have he := h.strip.1
  rw [width] at he
  apply le_of_mul_le_mul_right _ hd
  linarith only [he,hz,mul_le_mul_of_nonpos_left hl hv]

end Good

end

end Collatz.MarkSpacing
