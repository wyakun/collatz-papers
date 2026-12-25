module

public import Collatz.BinaryExit.Main
public import Collatz.Barrier.Span
public import Collatz.Separation.External

/-!
# Rounding at successive real observations
-/

@[expose] public section

namespace Collatz.RealMarks

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)

noncomputable section

def white (x : ℝ) : ℕ := if δ < |x-round x| then 1 else 0

def slip (a b x : ℝ) := round (b*x) - round (b/a * round (a*x))

variable {a b x : ℝ}

lemma residual (ha : 0 < a) (hb : 0 ≤ b) (hl : b ≤ 9*a) (x : ℝ) :
    |(slip a b x:ℝ)| ≤ |b*x-round (b*x)| + 9*|a*x-round (a*x)| + 1/2 := by
  have he : (slip a b x : ℝ) =
      -(b*x-round (b*x)) + b/a*(a*x-round (a*x)) +
        (b/a * round (a*x) - round (b/a * round (a*x))) := by
    simp only [slip,Int.cast_sub]
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sub_round _))
  apply le_trans (abs_add_le _ _)
  rw [abs_neg,abs_mul,abs_of_nonneg (div_nonneg hb ha.le)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mpr hl) (abs_nonneg _)) _

lemma slip_bound (ha : 0 < a) (hb : 0 ≤ b) (hl : b ≤ 9*a) (x : ℝ) :
    |slip a b x| ≤ 6 := by
  have h : |(slip a b x:ℝ)| ≤ 6 := by
    linarith only [residual ha hb hl x,abs_sub_round (a*x),abs_sub_round (b*x)]
  exact_mod_cast h

lemma slip_free (ha : 0 < a) (hb : 0 ≤ b) (hl : b ≤ 9*a)
    (hx : white (a*x) = 0) (hy : white (b*x) = 0) :
    slip a b x = 0 := by
  simp [white,Precision.δ] at hx hy
  have h : |(slip a b x:ℝ)| < 1 := by
    linarith only [residual ha hb hl x,hx,hy]
  have h' : |slip a b x| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

end

end Collatz.RealMarks
