module

public import Collatz.Watch.Late

/-!
# Recovering all integral parts from their sum
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

def total (g : Grid) (k : ℤ) (r : ℕ) := ∑ i ∈ range r, lift g k i

variable {g : Grid} {k l : ℤ} {i r : ℕ}

/-- Ordered initial numerators have ordered integral parts wherever
both lifts are visible. Only the half-open convention matters here. -/
lemma lift_mono (hk : Visible g k i) (hl : Visible g l i)
    (h : g.num k 0 ≤ g.num l 0) : lift g k i ≤ lift g l i := by
  rw [hk.1,hl.1] at h
  have he := le_of_mul_le_mul_left h (by positivity)
  by_contra! h'
  have hp := (g.powers i i).pos.1
  have hu := mul_le_mul_of_nonneg_left (show lift g l i + 1 ≤ lift g k i by omega) hp.le
  have hn : |g.num l i-g.num k i| < g.A i := numerator_spread (g.powers i i) _ _
  rw [abs_lt] at hn
  rw [mul_add,mul_one] at hu
  omega

lemma lift_of_sum (hk : ∀ j < r, Visible g k j) (hl : ∀ j < r, Visible g l j)
    (h : g.num k 0 ≤ g.num l 0) (he : total g k r = total g l r)
    (hi : i < r) : lift g k i = lift g l i := by
  have hu (j : ℕ) (hj : j < r) := lift_mono (hk j hj) (hl j hj) h
  by_contra hn
  exact he.not_lt (sum_lt_sum (fun j hj => hu j (mem_range.mp hj))
    ⟨i,mem_range.mpr hi,lt_of_le_of_ne (hu i hi) hn⟩)

end

end Collatz.Watch
