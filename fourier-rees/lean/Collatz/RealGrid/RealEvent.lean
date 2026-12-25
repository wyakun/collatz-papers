module

public import Collatz.RealGrid.Indices

/-!
# The final real mark lies within the stopping radius
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N H r t i n : ℕ} {k : ℤ} {x : Bits N}

namespace Exit

theorem last (h : Exit x u e k H r t) (ht : base n ≤ t) :
    t + mark (future n t x) (12*n) ≤ r := by
  by_contra! hj
  obtain ⟨w,hw⟩ := lift_exists h.kept le_rfl
  have hm := (mark_bound (future n t x) (12*n)).trans ((depth_le_base n).trans ht)
  exact h.stop (by omega) (hw.visible (h.past ht hj))

theorem covers (h : Exit x u e k H r t) (ht : base n ≤ t) (hy : Fast (future n t x))
    (hi : i ≤ 12*n) : t + mark (future n t x) i ≤ r :=
  (Nat.add_le_add_left (mark_mono hy hi le_rfl) t).trans (h.last ht)

lemma color (h : Exit x u e k H r t) (ht : base n ≤ t) (hy : Fast (future n t x))
    (hi : i ≤ 12*n) :
    RealMarks.white (multiplier (future n t x) i * amp (threshold u e k) (t,ones x (2*t))) =
      (whiteAt (grid u e x) δ k (t+mark (future n t x) i)).toNat := by
  obtain ⟨w,hw⟩ := lift_exists h.kept (h.covers ht hy hi)
  rw [mul_comm,multiplier,← h.later ((depth_le_base _).trans ht) (mark_bound _ _)]
  exact hw.color

end Exit

end

end Collatz.RealGrid
