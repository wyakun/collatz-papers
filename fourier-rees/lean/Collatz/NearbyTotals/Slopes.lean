module

public import Collatz.NearbyTotals.Recursion

/-!
# One step toward the binomial mean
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

structure Room (p : ℝ) (n T : ℕ) : Prop where
  bias : Bias p
  low : p ≤ 1/2
  size : 1 ≤ T
  mean : 4*(T:ℝ)^2 ≤ n*p

variable {p : ℝ} {n T a : ℕ}

lemma Room.space (h : Room p n T) :
    (T:ℝ) ≤ n*p ∧ n*p+T ≤ n := by
  have h₁ : (1:ℝ) ≤ T := by exact_mod_cast h.size
  have ht : (T:ℝ) ≤ n*p := by nlinarith [h.mean]
  exact ⟨ht,by nlinarith [h.low,Nat.cast_nonneg (α:=ℝ) n]⟩

lemma Room.up (h : Room p n T) (ha : (a:ℝ)+1 ≤ n*p+T) :
    (2*(T:ℝ)-1)*atom p n a ≤ 2*T*atom p n (a+1) := by
  have h₁ : (1:ℝ) ≤ T := by exact_mod_cast h.size
  have hp := h.bias
  have hx := hp.1
  have hy := sub_pos.mpr hp.2
  apply weak_ratio (atom_nonneg hp _ _) (by positivity) (ratio_identity p n a)
  have hb := mul_le_mul_of_nonneg_left (h.low) (show (0:ℝ) ≤ a+1 by positivity)
  have hc := mul_le_mul_of_nonneg_left ha (by linarith : (0:ℝ) ≤ 2*T-1/2)
  linarith only [hb,hc,h.mean,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) hx.le]

lemma Room.down (h : Room p n T) (ha : n*p ≤ (a:ℝ)+T) (hn : a < n) :
    (2*(T:ℝ)-1)*atom p n (a+1) ≤ 2*T*atom p n a := by
  have hp := h.bias
  have hx := hp.1
  have hy : 0 < (n:ℝ)-a := sub_pos.mpr (by exact_mod_cast hn)
  apply weak_ratio (atom_nonneg hp _ _) (by positivity) (ratio_identity p n a).symm
  have he := mul_le_mul_of_nonneg_left (le_of_lt hp.2) (Nat.cast_nonneg (α:=ℝ) T)
  rcases le_total (n*p) a with h₁|h₁
  · have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (sub_nonneg.mpr h₁)
    linarith only [hh,he,mul_pos hy hx]
  have hb : (a:ℝ)*p ≤ n*p/2 :=
    (mul_le_mul_of_nonneg_right h₁ hx.le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left h.low (by positivity : (0:ℝ) ≤ n*p)])
  linarith only [hb,he,h.mean,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) T)]

end

end Collatz.NearbyTotals
