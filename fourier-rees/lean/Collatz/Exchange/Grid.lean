module

public import Collatz.Exchange.Positions

/-!
# The grid determined by a binary segment
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Collatz.Subspace

/-- The modulus is ternary and the inverse multiplier is binary.
A depleted segment uses exponent zero. Only valid paths enter
the estimate, but every decision is defined on the full sample. -/
def height (u : ℕ) {n : ℕ} (w : Bits n) (j : ℕ) := u-ones w (2*j)

def depth (e j : ℕ) := e + 2*j

variable {u e j n : ℕ}

lemma ones_mono (w : Bits n) : Monotone (ones w) := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

lemma height_dec (u : ℕ) (w : Bits n) : Antitone (height u w) :=
  fun _ _ h => Nat.sub_le_sub_left (ones_mono w (Nat.mul_le_mul_left 2 h)) _

lemma depth_inc (e : ℕ) : Monotone (depth e) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _

def grid (u e : ℕ) {n : ℕ} (w : Bits n) :=
  Grid.ofPowers 3 2 (Or.inr ⟨rfl,rfl⟩) _ _ (height_dec u w) (depth_inc e)

lemma gain (w : Bits n) (u e j : ℕ) : (grid u e w).gain j = 4 := by
  change (2:ℤ)^(depth e (j+1)-depth e j)=4
  rw [show depth e (j+1)-depth e j = 2 by unfold depth; omega]
  norm_num

lemma height_step (w : Bits n) (u : ℕ) (h : 2*(j+1) ≤ n) :
    height u w j ≤ height u w (j+1) + 2 := by
  have h₁ := Opportunities.add_one w (show 2*j < n by omega)
  have h₂ := Opportunities.add_one w (show 2*j+1 < n by omega)
  have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have hb₁ := hb (Opportunities.letter w (2*j))
  have := hb (Opportunities.letter w (2*j+1))
  unfold height
  rw [show 2*(j+1)=2*j+1+1 by omega]
  omega

theorem short (w : Bits n) (u e : ℕ) {D : ℕ} (hd : 2*D ≤ n) :
    RunCost.Short (grid u e w) D where
  gain j _ := by rw [gain]; norm_num
  ratio j hj := by
    have hh := height_step (j := j) w u (by omega)
    have hi : (3:ℝ)^height u w j ≤ 3^(height u w (j+1)+2) :=
      pow_le_pow_right₀ (by norm_num) hh
    change ((↑((3:ℤ)^height u w j)):ℝ)/ ↑((3:ℤ)^height u w (j+1)) ≤ 9
    push_cast
    rw [div_le_iff₀ (by positivity)]
    rw [pow_add] at hi
    linarith

end

end Collatz.Exchange
