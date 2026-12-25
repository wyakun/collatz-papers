module

public import Collatz.Exchange.Moduli

/-!
# Many disjoint decoding intervals within one observation
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

def length (p : ℝ) (D : ℕ) := ⌈64*(p*D)⌉₊

def copies (p : ℝ) := ⌊1/(300*p)⌋₊ + 1

lemma copies_pos (p : ℝ) : 0 < copies p := Nat.succ_pos _

variable {s r h e D b : ℕ} {p v : ℝ} {x : Bits (2*D)}

lemma copies_lower (hp : 0 < p) : 1/300 ≤ p*(copies p:ℝ) := by
  have ht := (div_lt_iff₀ (by positivity : 0 < 300*p)).mp
    (Nat.lt_floor_add_one (1/(300*p)))
  rw [copies,Nat.cast_add,Nat.cast_one]
  linarith

lemma copies_upper (hp : 0 < p) (hp' : p ≤ 1/2000) : p*(copies p:ℝ) ≤ 1/250 := by
  have ht := (le_div_iff₀ (by positivity : 0 < 300*p)).mp
    (Nat.floor_le (by positivity : 0 ≤ 1/(300*p)))
  rw [copies,Nat.cast_add,Nat.cast_one]
  linarith

lemma length_lower (p : ℝ) (D : ℕ) : 64*(p*D) ≤ length p D :=
  Nat.le_ceil _

lemma length_upper (g : Range p v s r D h e) : (length p D:ℝ) ≤ 65*(p*D) := by
  unfold length
  linarith [Nat.ceil_lt_add_one (by linarith [g.budget] : 0 ≤ 64*(p*D)),g.budget]

theorem copies_fit (g : Range p v s r D h e) (hp : p ≤ 1/2000) :
    copies p * length p D ≤ D/3 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  have h₁ := mul_le_mul_of_nonneg_left (length_upper g) (Nat.cast_nonneg (α := ℝ) (copies p))
  have h₂ := mul_le_mul_of_nonneg_right (copies_upper g.bias.1 hp) (Nat.cast_nonneg (α := ℝ) D)
  have ht : (copies p:ℝ) * (length p D:ℝ) * 3 ≤ D := by
    linarith [Nat.cast_nonneg (α := ℝ) D]
  exact_mod_cast ht

lemma length_paid (g : Range p v s r D h e) :
    σ r*s ≤ ((length p D/2:ℕ):ℝ) + 2 := by
  have ht : (length p D:ℝ) ≤ 2*((length p D/2:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : length p D ≤ 2*(length p D/2)+1)
  linarith only [ht,length_lower p D,g.low,g.scale]

lemma length_cost (g : Range p v s r D h e) :
    20*(p*D) < 2*((length p D-1-length p D/2:ℕ):ℝ) := by
  have ht : (length p D:ℝ) ≤ 2*((length p D-1-length p D/2:ℕ):ℝ)+2 := by
    exact_mod_cast (by omega : length p D ≤ 2*(length p D-1-length p D/2)+2)
  linarith only [ht,length_lower p D,g.budget]

end

end Collatz.Exchange
