module

public import Collatz.RealDecay.Envelope

/-!
# A single estimate for every admissible bias and starting phase
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

variable {H N i n : ℕ} {p C d β : ℝ}

lemma real_estimate (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hC : 0 < C) (hb : Bound C) (hn : level i = n) (hi : 33 ≤ i)
    (hl : Large C n) (hN : 6*H ≤ N) (hβ : 0 < β) (u e : ℕ) (k : ℤ) :
    E p (fun x : Bits N => BinaryExit.realPart β H i k (grid u e x)) ≤
      budget d / v n + exp (-(β/20)*n) := by
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  exact (E_mono hp (majorize hβ (by omega : 1 ≤ i) hn hN p u e k)).trans
    (allowance_mean hd h₁ h₂ (enough hi hn) hC hb hl hN _ _)

lemma at_most_one (hp : Bias p) (hβ : 0 < β)
    (H i u e : ℕ) (k : ℤ) :
    E p (fun x : Bits N => BinaryExit.realPart β H i k (grid u e x)) ≤ 1 := by
  refine le_trans ?_ (E_const (n:=N) p _).le
  apply E_mono hp
  intro x
  rw [BinaryExit.realPart]
  split
  · rw [oneScale]
    split
    · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    exact zero_le_one
  exact zero_le_one

end

end Collatz.RealDecay
