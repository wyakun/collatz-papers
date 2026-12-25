module

public import Collatz.Exchange.Inputs

/-!
# The common linear scale and both exponents in a segment
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Fourier

/-- A common small scale on the band, used for both ranges of the bias. -/
def σ (r : ℕ) := margin r/16

lemma σ_pos (r : ℕ) : 0 < σ r := div_pos (margin_pos _) (by norm_num)

lemma σ_small (r : ℕ) : σ r ≤ 1 := by
  unfold σ
  linarith [margin_small r]

/-- Here p is the Bernoulli parameter, h the additional ternary
exponent and e the entering binary exponent. -/
structure Range (p v : ℝ) (s r D h e : ℕ) : Prop where
  bias : Bias p
  scale : 2 ≤ σ r*s
  width : v ≤ σ r/8
  low : 64*(σ r*s) ≤ p*D
  high : p*D ≤ s
  shift : (h:ℝ) ≤ v*s
  inverse : p*e ≤ 4*s

variable {s r h e D b : ℕ} {p v : ℝ} {x : Bits (2*D)}

lemma Range.width_le (g : Range p v s r D h e) : v ≤ 1 :=
  g.width.trans (by linarith [σ_small r])

lemma Range.budget (g : Range p v s r D h e) : 128 ≤ p*D := by
  linarith [g.scale,g.low]

lemma Range.large (g : Range p v s r D h e) : 128 ≤ D := by
  have hv := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) D) g.bias.2.le
  exact_mod_cast g.budget.trans hv

lemma Range.heights (g : Range p v s r D h e) (hx : Admissible p D b x)
    {j : ℕ} (hj : j ≤ D) :
    p*D ≤ height (b+h) x j ∧ (height (b+h) x j:ℝ) ≤ 10*(p*D) := by
  have ht : ones x (2*j) ≤ count x := ones_mono x (Nat.mul_le_mul_left 2 hj)
  have hl : count x ≤ b := by
    exact_mod_cast ((le_add_of_nonneg_left (by linarith [g.budget] : 0 ≤ p*D)).trans hx.2)
  have hh : (h:ℝ) ≤ p*D := by
    linarith [g.shift,mul_le_mul_of_nonneg_right g.width (Nat.cast_nonneg (α := ℝ) s),
      g.low,g.scale]
  rw [height,Nat.cast_sub (by omega),Nat.cast_add]
  exact ⟨by linarith only [hx.2,Nat.cast_le (α := ℝ) |>.mpr ht,Nat.cast_nonneg (α := ℝ) h],
    by linarith only [hh,g.budget,hx.1,Nat.cast_nonneg (α := ℝ) (ones x (2*j))]⟩

theorem narrow_band (v : ℝ) (s : ℕ) : Moment.Narrow (band (cutoff v s)) s v := by
  intro k hk
  obtain ⟨hk,hb⟩ := mem_erase.mp hk
  refine ⟨hk,?_⟩
  have hh : |k| < (cutoff v s:ℤ) := abs_lt.mpr (mem_Ioo.mp hb)
  have ht : (|k|:ℤ) ≤ ↑⌊GapLaw.radius v s⌋₊ := by
    rw [Precision.cutoff,Nat.cast_succ] at hh
    omega
  rw [← GapLaw.radius_eq]
  apply le_trans _ (Nat.floor_le (GapLaw.radius_pos v s).le)
  exact_mod_cast ht

end

end Collatz.Exchange
