module

public import Collatz.SparseMoment.Comparison

/-!
# A discounted moment without an admissibility restriction
-/

@[expose] public section

namespace Collatz.SparseMoment

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open Opening (discount scale)
open NearbyTotals (bonus)

noncomputable section

variable {β p : ℝ} {H D N : ℕ}

def raw (β p : ℝ) (H D u e : ℕ) (k : ℤ) (x : Bits N) :=
  exp (-(β*p)*seen (grid u e x) k D +
    2*(amount β*p*RunCost.cost (whiteAt (grid u e x) δ k) H))

theorem raw_le (hβ : 0 < β) (hp : Bias p) (H D u e : ℕ) (k : ℤ) (x : Bits N) :
    raw β p H D u e k x ≤ exp 1 * (1 + Opening.whole p discount H H D u e k x +
      exp (Sliding.bill p H H D u e k x/20)) := by
  have he := compare hβ hp (RunCost.cost (whiteAt (grid u e x) δ k) H)
    (seen (grid u e x) k D) (Sliding.penalty p H H u e k x) (by positivity)
  apply (exp_le_exp.mpr he).trans
  rw [exp_add]
  exact mul_le_mul_of_nonneg_left (blend (r_pos hβ hp) (s_pos hβ) (joint hβ hp) _ _)
    (exp_pos _).le

theorem estimate (hβ : 0 < β) (hp : Bias p) (hp' : p ≤ 1/8)
    (hd : 2*H ≤ D) (hn : 2*D ≤ N) (u e : ℕ) (k : ℤ) :
    E p (raw β p H D u e k (N:=N)) ≤ 4*exp 1 := by
  apply (E_mono hp (raw_le hβ hp H D u e k)).trans
  rw [E_mul,E_add,E_add,E_const,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h₁ := Opening.renewal hp hp' (le_refl H) hd hn u e k
  have h₂ := Sliding.estimate hp (by linarith) H H u e k hd hn
  linarith only [h₁,h₂]

end

end Collatz.SparseMoment
