module

public import Collatz.Opening.RealTilt

/-!
# A summable real cost and the first binary obstruction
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

lemma short_words (hl : L < H) (hn : 4*H ≤ N) :
    2*(L+1) ≤ N := by omega

theorem real_sum (hp : Bias p) (hp' : p ≤ 1/8) (hn : 4*H ≤ N)
    (u e : ℕ) (k : ℤ) :
    (∑ L ∈ range H, E p (realCost L u e k (N:=N))) ≤ 9 := by
  have h : exp (-(1/8)) ≤ 8/9 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (1/8)]
  refine le_trans (sum_le_sum fun L hL =>
    (real_mean hp hp' (by have := mem_range.mp hL; omega : 2*L ≤ N) u e k).trans
      (pow_le_pow_left₀ (exp_pos _).le h L)) ?_
  have := Watch.geometric (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num) H
  linarith only [this]

lemma First.visible (h : First (grid u e x) k L) (hn : 2*L ≤ N) :
    ∀ j < L, Watch.Visible (grid u e x) k j := by
  intro j hj
  exact Watch.visible_black ((Exchange.short x u e hn).valid (by norm_num [Precision.δ]) k)
    (fun i _ => gain _ _ _ _) hj (fun i hi => h.black i (by omega))

lemma First.break_at (h : First (grid u e x) k (t+1)) (hn : 2*(t+1) ≤ N)
    (hd : ¬divides (t+1) u e k) : Break (numerator (3^u) (2^e) k) t := by
  have he := (h.visible hn t (by omega)).1
  rw [origin] at he
  exact ⟨⟨_,he⟩,hd⟩

end

end Collatz.Opening
