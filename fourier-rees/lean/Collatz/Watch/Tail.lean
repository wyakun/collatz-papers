module

public import Collatz.Watch.Cylinder

/-!
# The real part of a carry record
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {g : Grid} {k l : ℤ} {i r : ℕ}

lemma carry_visible (hk : Visible g k i) (hk' : Visible g k (i+1))
    (hg : g.gain i = 4) :
    g.A (i+1)*g.carry k i =
      g.A i*lift g k i - 4*(g.A (i+1)*lift g k (i+1)) := by
  have h := hk.1.symm.trans hk'.1
  rw [pow_succ,mul_assoc] at h
  have he := mul_left_cancel₀ (by positivity : (4:ℤ)^i ≠ 0) h
  rw [g.carry_eq,hg]
  linarith only [he]

theorem real_carry (hk : ∀ j < r, Visible g k j) (hl : ∀ j < r, Visible g l j)
    (hg : g.gain i = 4) (he : total g k r = total g l r) (hi : i+1 < r) :
    g.carry k i = g.carry l i := by
  have hh (j : ℕ) (hj : j < r) : lift g k j = lift g l j := by
    rcases le_total (g.num k 0) (g.num l 0) with h|h
    · exact lift_of_sum hk hl h he hj
    exact (lift_of_sum hl hk h he.symm hj).symm
  apply mul_left_cancel₀ (g.powers (i+1) i).pos.1.ne'
  rw [carry_visible (hk i (by omega)) (hk _ hi) hg,
    carry_visible (hl i (by omega)) (hl _ hi) hg,hh i (by omega),hh _ hi]

def box (r : ℕ) := (r+1)^2

lemma total_bound (hk : ∀ j < r, Visible g k j) : |total g k r| ≤ (box r:ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum (g := fun _ => (r:ℤ)) ?_) ?_
  · intro j hj
    have h := mem_range.mp hj
    exact (hk j h).2.trans (by omega)
  rw [sum_const,card_range,nsmul_eq_mul,box]
  push_cast
  nlinarith [(show 0 ≤ (r:ℤ) by omega)]

end

end Collatz.Watch
