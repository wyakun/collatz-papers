module

public import Collatz.SparseBlocks.Window

/-!
# Shrinking the terminal numerator across the zero increments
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

variable {u e K N t : ℕ} {k : ℤ} {y : Bits N}

lemma black_bound {g : Grid} {j : ℕ} (h : ¬White g k j) :
    100000*|g.num k j| ≤ g.A j := by
  have hh : |phase g k j| ≤ δ := by simpa [White,whiteAt] using h
  have hA : (0:ℝ) < g.A j := by exact_mod_cast (g.powers j j).pos.1
  rw [phase,abs_div,abs_of_pos hA,Precision.δ,div_le_div_iff₀ hA
    (by norm_num),one_mul,mul_comm] at hh
  exact_mod_cast hh

lemma Dark.formula (h : Dark K u e k y t) (hn : 2*t ≤ N) :
    (grid u e y).num k (t-tail K) =
      4^(tail K-1) * (grid u e y).num k (t-1) := by
  have ht := tail_pos K
  have hs := h.start
  have hu := (Exchange.short y u e hn).segment
    (show t-tail K+tail K ≤ t by omega)
  have he := Watch.first_black (g:=segment (grid u e y) (t-tail K))
    (hu.valid (by norm_num [Precision.δ]) k) (fun j _ => gain y u e (t-tail K+j))
    (show tail K-1 < tail K by omega)
    (fun j hj => h.black (t-tail K+j) (by omega))
  change (grid u e y).num k (t-tail K+0) =
    4^(tail K-1) * (grid u e y).num k (t-tail K+(tail K-1)) at he
  rwa [Nat.add_zero,show t-tail K+(tail K-1) = t-1 by omega] at he

theorem Dark.shrink (h : Dark K u e k y t) (hn : 2*t ≤ N) :
    100000*|(grid u e y).num k (t-1)| * 4^(tail K-1) ≤ (grid u e y).A (t-1) := by
  have ht := tail_pos K
  have hs := h.start
  have hb := black_bound (h.black (t-tail K) (by omega))
  rw [h.formula hn,abs_mul,abs_of_pos (by positivity : (0:ℤ)<4^(tail K-1)),
    h.modulus le_rfl (by omega)] at hb
  rw [h.modulus (by omega) (by omega)]
  linarith only [hb]

end

end Collatz.SparseBlocks
