module

public import Collatz.SparseBlocks.Numerator

/-!
# The carry on the last zero increment
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {K N t u e a b : ℕ} {k : ℤ} {y : Bits N}

lemma Dark.step (h : Dark K u e k y t) :
    (grid u e y).A t * (grid u e y).carry k (t-1) =
      4*(grid u e y).num k t - (grid u e y).num k (t-1) := by
  have ht := h.pos
  have he := (grid u e y).carry_eq k (t-1)
  rwa [Nat.sub_add_cancel ht,gain] at he

lemma Dark.small (h : Dark K u e k y t) :
    |(grid u e y).carry k (t-1)| < 4 := by
  let g := grid u e y
  have ha := (g.powers t t).pos.1
  have hl := black_bound (h.black (t-1) (by have := h.pos; omega))
  have ht := tail_pos K
  rw [h.modulus (by omega) (by omega)] at hl
  have hh := Collatz.Subspace.centered_bounds ha (k * Int.gcdB (g.A t) (g.C t))
  change -g.A t < 2*g.num k t ∧ 2*g.num k t ≤ g.A t at hh
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [← abs_of_pos ha,← abs_mul,h.step,abs_of_pos ha]
  change 100000*|g.num k (t-1)| ≤ g.A t at hl
  have hb := le_abs_self (g.num k (t-1))
  have hb' := neg_le_abs (g.num k (t-1))
  change |4*g.num k t - g.num k (t-1)| < g.A t * 4
  rw [abs_lt]
  constructor <;> linarith only [hh,hl,ha,hb,hb']

end

end Collatz.SparseBlocks
