module

public import Collatz.Exchange.Decisions

/-!
# Factorization of the actual exchange weight on admissible paths
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Matching Fourier
open Opportunities (place)

variable {n s r D : ℕ} {p γ : ℝ}

def weight (p γ : ℝ) (h e D b : ℕ) (k : ℤ) (x : Bits (2*D)) :=
  if Admissible p D b x then exp (-γ * successes D (b+h) e k x) else 0

def amounts (p γ : ℝ) (h l : ℕ) (k : ℤ) : Weights :=
  fun c b w => weight p γ h (c.start+l+2) c.pairs b k w

def actual (γ : ℝ) (h l r : ℕ) (k : ℤ) (w : Bits n) :=
  exp (-γ * hits (selection n r (piece n)) (success (right (n+1) h l k) δ (place w)))

lemma weight_unit {h e b : ℕ} (hγ : 0 < γ) (k : ℤ) (x : Bits (2*D)) :
    0 ≤ weight p γ h e D b k x ∧ weight p γ h e D b k x ≤ 1 := by
  unfold weight
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem factor {w : Bits n} (hs : count w + 1 = s) (hg : Good p s r w)
    (γ : ℝ) (h l : ℕ) (k : ℤ) :
    actual γ h l r k w = productWeight (amounts p γ h l k) s (piece n) r w := by
  rw [actual,actual_hits w hs (pieces n r),Nat.cast_sum,mul_sum,exp_sum,productWeight]
  apply prod_congr rfl
  intro i hi
  unfold segmentWeight amounts weight
  exact (ite_eq_left (hg i (mem_range.mp hi))).symm

end

end Collatz.Exchange
