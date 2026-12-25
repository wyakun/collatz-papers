module

public import Collatz.RealGrid.Visible

/-!
# The real crossing at the grid threshold
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

def threshold (u e : ℕ) (k : ℤ) := log (δ / |initialValue u e k|)

variable {u e N H r t : ℕ} {k : ℤ} {x : Bits N}

lemma above_iff (hx : initialValue u e k ≠ 0) (x : Bits N) (j : ℕ) :
    δ < |raw u e k x j| ↔ threshold u e k < position A B x j := by
  have h := abs_pos.mpr hx
  rw [threshold,Real.log_lt_iff_lt_exp (div_pos Precision.δ_pos h),div_lt_iff₀ h,
    raw,abs_mul,abs_of_pos (exp_pos _),mul_comm]

namespace Exit

lemma nonneg (h : Exit x u e k H r t) (ht : 0 < t) : 0 ≤ threshold u e k := by
  have hl := h.below ht
  rw [zero_raw] at hl
  exact Real.log_nonneg ((one_le_div (abs_pos.mpr h.nonzero)).mpr hl)

lemma event (h : Exit x u e k H r t) :
    Event (threshold u e k) (t,ones x (2*t)) x := by
  refine ⟨rfl,(above_iff h.nonzero x t).mp h.above,?_⟩
  intro j hj
  exact le_of_not_gt (fun he => (h.below hj).not_gt ((above_iff h.nonzero x j).mpr he))

lemma amplitude (h : Exit x u e k H r t) :
    amp (threshold u e k) (t,ones x (2*t)) = |raw u e k x t| := by
  rw [amp,exp_sub,threshold,exp_log (div_pos Precision.δ_pos (abs_pos.mpr h.nonzero)),
    raw,abs_mul,abs_of_pos (exp_pos _),value,position]
  have hpos := Precision.δ_pos
  have hx := abs_pos.mpr h.nonzero
  dsimp only
  field_simp

end Exit

end

end Collatz.RealGrid
