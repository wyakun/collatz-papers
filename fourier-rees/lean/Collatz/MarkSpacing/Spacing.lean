module

public import Collatz.MarkSpacing.Distance

/-!
# Time separation of candidates in one final interval
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

def Large (C : ℝ) (n : ℕ) := C*243 < δ*(v n:ℝ)^4

variable {C p z : ℝ} {n : ℕ} {P R : Point}

theorem Good.separation (h : Good p z n P) (h' : Good p z n R)
    (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    (he : (4:ℝ)^(12*n) * |amp z P-amp z R| ≤ 1) (hne : P ≠ R) :
    (v n:ℝ)^4 ≤ |(P.1:ℝ)-R.1| := by
  by_contra! ht
  have hh := hb _ _ (nonzero hne)
  rw [← form] at hh
  have hs := h.size_le h' ht
  have hc : 1 ≤ C * |value P-value R| * (3*(v n:ℝ)^4)^5 :=
    hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 5)
      (by positivity))
  rw [target] at he
  have hl := (mul_le_mul_of_nonneg_left (h.amp_distance h')
    (by positivity : 0 ≤ (v n:ℝ)^24)).trans he
  have hd := Precision.δ_pos
  apply not_le.mpr hn
  calc
    δ*(v n:ℝ)^4 ≤ δ*(v n:ℝ)^4*(C * |value P-value R| * (3*(v n:ℝ)^4)^5) :=
      le_mul_of_one_le_right (by positivity) hc
    _ = C*243*((v n:ℝ)^24*(δ * |value P-value R|)) := by ring
    _ ≤ C*243 := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hl (show 0 ≤ C*243 by positivity)

end

end Collatz.MarkSpacing
