module

public import Collatz.Opening.BinaryPrice

/-!
# Discounting a normal first observation
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

open Collatz.Subspace (numerator)
open BinaryExit (Break origin)

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

/-- The normal case excludes all the exceptional payments. -/
def Normal (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  index L ≤ 4*Watch.seen (grid u e x) k (stop L) ∨ Counted p L u e k x

lemma Normal.paid (h : Normal p L u e k x) (hb : 8 ≤ b) :
    slope*units L ≤ slope + b/2 * Watch.seen (grid u e x) k (stop L) + credit p L u e k x := by
  rcases h with h|h
  · have hh : (index L:ℝ) ≤ 4*(Watch.seen (grid u e x) k (stop L):ℝ) := by exact_mod_cast h
    have hi : slope*(index L:ℝ) ≤ index L :=
      mul_le_of_le_one_left (by positivity) (by linarith [slope_le])
    unfold units
    linarith only [hi,hh,credit_nn p L u e k x,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (Watch.seen (grid u e x) k (stop L)))]
  rw [credit,ite_eq_left h]
  have hh : slope*units L ≤ units L :=
    mul_le_of_le_one_left (units_pos L).le (by linarith [slope_le])
  have hb' : 0 ≤ b/2 * Watch.seen (grid u e x) k (stop L) := by
    have : 0 ≤ b := by linarith
    positivity
  linarith only [hh,hb',slope_pos]

lemma First.fee_le (hf : First (grid u e x) k L) (hb : 8 ≤ b) (p : ℝ)
    {z : ℝ} (hz : slope*units L ≤ z + b/2 * Watch.seen (grid u e x) k (stop L) +
      credit p L u e k x) : fee p b L u e k x ≤ exp (-b/2)*exp z := by
  have hh : (1:ℝ) ≤ Watch.seen (grid u e x) k (stop L) := by
    exact_mod_cast hf.one (stop_lt L)
  rw [fee,← exp_add,exp_le_exp]
  linarith only [hz,mul_le_mul_of_nonneg_left hh (show 0 ≤ b by linarith)]

lemma First.unconditional (hf : First (grid u e x) k L) (hb : 8 ≤ b) (p : ℝ) :
    fee p b L u e k x ≤ exp (-b/2)*((10/9:ℝ)*boost L) := by
  rw [← boost_eq]
  have : 0 ≤ b := by linarith
  apply hf.fee_le hb p
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (credit_nn _ _ _ _ _ _)

end

end Collatz.Opening
