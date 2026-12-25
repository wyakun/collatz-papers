module

public import Collatz.Opening.RealExit

/-!
# A biased exponential estimate on real exits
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

def realCost (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  boost L * score (0 < L ∧ First (grid u e x) k L ∧ divides L u e k)

lemma real_nn (L u e : ℕ) (k : ℤ) (x : Bits N) : 0 ≤ realCost L u e k x :=
  mul_nonneg (boost_pos L).le (score_ge _)

lemma real_cost_le (L u e : ℕ) (k : ℤ) (x : Bits N) :
    realCost L u e k x ≤
      exp ((L:ℝ)/8 - L/2) * exp ((1/2:ℝ)*ones x (2*L)) := by
  rw [realCost,← exp_add]
  by_cases h : 0 < L ∧ First (grid u e x) k L ∧ divides L u e k
  · rw [score_of h,mul_one]
    apply (boost_le L).trans
    have hh : (L:ℝ) < ones x (2*L) := by exact_mod_cast h.2.1.many h.1 h.2.2
    exact exp_le_exp.mpr (by linarith)
  rw [score_zero h,mul_zero]
  exact (exp_pos _).le

theorem generating_le (hp : Bias p) (hp' : p ≤ 1/8) (hn : 2*L ≤ N) :
    E p (fun x : Bits N => exp ((1/2:ℝ)*ones x (2*L))) ≤ exp ((L:ℝ)/4) := by
  rw [Exchange.exponential p _ hn]
  have he : exp (1/2:ℝ) ≤ 2 := by linarith only [Exchange.exp_upper (le_refl (1/2:ℝ))]
  have hz : 0 ≤ 1+p*(exp (1/2:ℝ)-1) := by nlinarith [hp.1,hp.2,exp_pos (1/2)]
  have hu : 1+p*(exp (1/2:ℝ)-1) ≤ exp (1/8) := by
    linarith only [hp',mul_le_mul_of_nonneg_left he hp.1.le,add_one_le_exp (1/8)]
  apply (pow_le_pow_left₀ hz hu _).trans_eq
  rw [← exp_nat_mul]
  push_cast
  ring_nf

theorem real_mean (hp : Bias p) (hp' : p ≤ 1/8) (hn : 2*L ≤ N) (u e : ℕ) (k : ℤ) :
    E p (realCost L u e k (N:=N)) ≤ (exp (-(1/8)))^L := by
  apply (E_mono hp (real_cost_le L u e k)).trans
  rw [E_mul]
  refine (mul_le_mul_of_nonneg_left (generating_le hp hp' hn) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_nat_mul]
  ring_nf

end

end Collatz.Opening
