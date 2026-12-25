module

public import Collatz.Exchange.Predictable

/-!
# From white costs to actual exchanges on the admissible event
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Conditioning

/-- A moment of the record cost for a single frequency. Only the
white count, before inspecting the current pair, is charged here. -/
def discounted (p β : ℝ) (h e D b : ℕ) (k : ℤ) (J : Bits (2*D) → ℝ)
    (x : Bits (2*D)) :=
  if Admissible p D b x then
    exp (-β * whites D (b+h) e k x + 2*J x) else 0

def Discount (p β : ℝ) (h e D b : ℕ) (J : ℤ → Bits (2*D) → ℝ) (C : ℝ) :=
  ∀ k : ℤ, E p (discounted p β h e D b k (J k)) ≤ C

variable {D b h e : ℕ} {p β γ C : ℝ} {J : ℤ → Bits (2*D) → ℝ}

lemma two_charges (p β γ : ℝ) (h e D b : ℕ) (k : ℤ)
    (J : Bits (2*D) → ℝ) (x : Bits (2*D)) :
    weight p γ h e D b k x * exp (J x) ≤ (1/2) *
      (tilted β γ (whites D (b+h) e k x) (successes D (b+h) e k x) +
        discounted p β h e D b k J x) := by
  simp only [weight,discounted,tilted]
  split
  · rw [← exp_add,one_div,inv_mul_eq_div]
    convert Moment.pair_average (β * whites D (b+h) e k x - 2*γ*successes D (b+h) e k x)
      (-β * whites D (b+h) e k x + 2*J x) using 3
    ring
  rw [zero_mul]
  positivity

theorem weighted (hp : Bias p) (hg : gate p β γ ≤ 1)
    (ht : Discount p β h e D b J C) (k : ℤ) :
    E p (fun x => weight p γ h e D b k x * exp (J k x)) ≤ (1+C)/2 := by
  have hh := (predictable (b+h) e D k).estimate hp hg
  apply (E_mono hp (two_charges p β γ h e D b k (J k))).trans
  rw [E_mul,E_add]
  linarith only [hh,ht k]

end

end Collatz.Exchange
