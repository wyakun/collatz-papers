module

public import Collatz.NearbyTotals.Exponential

/-!
# A binomial smoothing block
-/

@[expose] public section

namespace Collatz.NearbyTotals

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks

noncomputable section

variable {K N n : ℕ} {p : ℝ}

def value (K u e : ℕ) (k : ℤ) (y : Bits N) :=
  prize K (Bad K u e k y) (Good K u e k y)

theorem moment (h : Room p n (period K))
    (hn : 2*(tail K+span K+K) ≤ N) (u e : ℕ) (k : ℤ) (y : Bits N) :
    E p (fun x : Bits n => exp (value K (u-count x) e k y)) ≤ 1 := by
  have hl := E_mono h.bias (fun x : Bits n =>
    linear K (Bad K (u-count x) e k y) (Good K (u-count x) e k y))
  rw [E_sub,E_add,E_const,E_mul,E_mul] at hl
  apply le_trans hl
  linarith only [probability h hn u e k y]

def smooth (p : ℝ) (K : ℕ) := ⌈(period K:ℝ)^4/p⌉₊
def size (p : ℝ) (K : ℕ) := smooth p K + tail K + span K + K

lemma size_pos (p : ℝ) (K : ℕ) : 0 < size p K := by
  have := tail_pos K
  rw [size]
  omega

lemma smooth_lower (hp : Bias p) (K : ℕ) :
    (period K:ℝ)^4 ≤ smooth p K * p := (div_le_iff₀ hp.1).mp (Nat.le_ceil _)

lemma smooth_upper (hp : Bias p) (K : ℕ) :
    smooth p K * p ≤ (period K:ℝ)^4 + p := by
  have := hp.1
  have h : (smooth p K:ℝ) < (period K:ℝ)^4 / p + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have he := mul_lt_mul_of_pos_right h hp.1
  rw [add_mul,div_mul_cancel₀ _ hp.1.ne',one_mul] at he
  exact he.le

lemma room (hp : Bias p) (hp' : p ≤ 1/2) (K : ℕ) : Room p (2*smooth p K) (period K) := by
  refine ⟨hp,hp',period_pos K,?_⟩
  have h : 2 ≤ (period K:ℝ)^2 := by nlinarith [period_real K]
  push_cast
  nlinarith only [smooth_lower hp K,mul_le_mul_of_nonneg_right h (sq_nonneg (period K:ℝ))]

end

end Collatz.NearbyTotals
