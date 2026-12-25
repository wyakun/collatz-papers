module

public import Collatz.BinaryExit.Hits

/-!
# Visibility before possible exhaustion of the ternary modulus
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {n u e j t i : ℕ} {X k : ℤ}

/-- At any visible location the actual quotient is controlled. -/
lemma lift_size {g : Grid} (hv : Visible g k j)
    (hx : g.num k 0 = 4^(j+i)*X) :
    (4:ℤ)^i*|X| ≤ ((j:ℤ)+2)*g.A j := by
  have he := hv.1
  rw [hx,pow_add,mul_assoc] at he
  have hh := mul_left_cancel₀ (by positivity : (4:ℤ)^j ≠ 0) he
  have hg := (g.powers j j).pos.1
  have hb := centered_bounds hg (k * Int.gcdB (g.A j) (g.C j))
  change -(g.A j) < 2*g.num k j ∧ 2*g.num k j ≤ g.A j at hb
  have h : |g.num k j| ≤ g.A j := abs_le.mpr ⟨by omega,by omega⟩
  rw [← abs_of_nonneg (by positivity : (0:ℤ) ≤ 4^i),← abs_mul,hh]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos hg]
  nlinarith only [h,mul_le_mul_of_nonneg_left hv.2 hg.le]

lemma letters_bound (x : Bits n) {m s : ℕ} (hs : s ≤ m) (hm : m ≤ n) :
    ones x m ≤ ones x s + (m-s) := by
  induction m,hs using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hw (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have h1 := Opportunities.add_one x (show m < n by omega)
    have h2 := hw (Opportunities.letter x m)
    specialize ih (by omega)
    omega

lemma earlier (x : Bits n) (hi : Nat.log 2 (t+2) = i)
    (hi' : 1 ≤ i) (hv : ∀ j ≤ t, Visible (grid u e x) k j)
    (hx : (grid u e x).num k 0 = 4^t*X) (hx' : X ≠ 0) (hit : i ≤ t) :
    ∃ j ≤ t, t = j+i ∧ ones x (2*j) < u ∧ |X| ≤ 3^(u-ones x (2*j)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hit
  have hu : (j:ℤ)+2 < 4^i := by
    have he : j+i+2 < 2^(2*i) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+i+2)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_mul] at he
    exact_mod_cast (show j+2 < (4:ℕ)^i by change j+i+2 < (4:ℕ)^i at he; omega)
  have hs := lift_size (i:=i) (hv j (by omega)) hx
  change (4:ℤ)^i*|X| ≤ ((j:ℤ)+2)*3^(u-ones x (2*j)) at hs
  have hs' := hs.trans_lt (mul_lt_mul_of_pos_right hu (by positivity))
  have hb := lt_of_mul_lt_mul_left hs' (by positivity)
  refine ⟨j,by omega,rfl,?_,hb.le⟩
  by_contra! hn
  rw [Nat.sub_eq_zero_of_le hn,pow_zero] at hb
  have := abs_pos.mpr hx'
  omega

end

end Collatz.BinaryExit
