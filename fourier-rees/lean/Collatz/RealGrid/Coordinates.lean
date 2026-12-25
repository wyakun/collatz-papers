module

public import Collatz.RealGrid.Ratio

/-!
# White points agree with the marked real tests
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

open Rees

lemma test_round (x : ℝ) : δ < |x-round x| ↔ Away x δ :=
  ⟨fun h j => h.trans_le (round_le x j),fun h => h (round x)⟩

lemma abs_away (x : ℝ) : Away |x| δ ↔ Away x δ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  constructor
  · intro hx j
    have he := hx (-j)
    rw [Int.cast_neg,neg_sub_neg,abs_sub_comm] at he
    exact he
  intro hx j
  have he := hx (-j)
  rw [Int.cast_neg] at he
  rwa [show -x-(j:ℝ) = -(x- -(j:ℝ)) by ring,abs_neg]

variable {u e N j : ℕ} {k w : ℤ} {x : Bits N}

theorem Lift.away (h : Lift u e k x j w) :
    Away (raw u e k x j) δ ↔ White (grid u e x) k j := by
  obtain ⟨m,hm⟩ := h.translate
  rw [hm,Exchange.away_period,Exchange.away_center (abs_phase _ _ _),
    White,whiteAt,decide_eq_true_eq]

theorem Lift.color (h : Lift u e k x j w) :
    RealMarks.white |raw u e k x j| = (whiteAt (grid u e x) δ k j).toNat := by
  rw [RealMarks.white]
  have he := (test_round |raw u e k x j|).trans ((abs_away _).trans h.away)
  rw [if_congr he rfl rfl,White]
  cases whiteAt (grid u e x) δ k j <;> simp

end

end Collatz.RealGrid
