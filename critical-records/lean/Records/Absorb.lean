module

public import Records.MiddleScale
public import Records.PrecisionScale

/-! Absorption of all numerical costs into the error in (V). The comparison law has its own smaller error. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

open GapLaw (loss)

variable {α δ κ A C D V : ℝ} {n p f m J l d r : ℕ} {cs : List Cut} {z : Params}

def totalC (δ C D A V : ℝ) (r : ℕ) :=
  2*(r:ℝ)+5*(3^r+1)+2*(A+midC δ C D+3)+2^r*V

lemma totalC_pos (hd : 0 < δ) (hc : 0 < C) (hD : 0 ≤ D) (ha : 0 < A) (hv : 0 < V) (r : ℕ) :
    0 < totalC δ C D A V r := by
  have := midC_pos hd hc hD
  unfold totalC
  positivity

lemma block_bound (hv : 0 < V) (hn : 0 < n) (hw : 0 ≤ volume cs) (hr : cs.length ≤ r) :
    blockError V n cs ≤ (2^r*V)*volume cs*loss 8 n := by
  have ht := GapLaw.loss_pos 8 hn
  have hh : (2:ℝ)^cs.length-1 ≤ 2^r :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hr)
  rw [blockError]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hw)
    (mul_pos hv ht).le)
  exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
theorem Good.absorb (h : Good δ κ C n z) (hc : 0 < C) (hD : 0 ≤ D)
    (hd : 0 < δ) (ha : 0 < A) (hv : 0 < V) (hn : 0 < n) (ht : 1 ≤ x n)
    (hs : |n*log 3-((l+d:ℕ):ℝ)*log 2| ≤ D) (hS : ((l+d:ℕ):ℝ) ≤ 3*n)
    (hcl : Clocks δ α n p m J l f) (hR : rare p ≤ unit n)
    (hw : 0 < volume cs) (hr : cs.length ≤ r) (hi : small δ n ≤ volume cs * unit n) :
    finitePrice V A κ δ cs l d n p m J z.k z.L (trial n) z.Q z.H z.R z.g z.W z.B z.U (a n)
      ≤ totalC δ C D A V r * volume cs * rateV n := by
  have hu := unit_le hn ht
  have hu' : 0 < unit n := exp_pos _
  have hr' := hu'.trans_le hu
  have hj := hcl.jlow
  have hm : δ*n ≤ m := hj.trans (by exact_mod_cast hcl.jle)
  have h₀ := h.middle hc hD hd hn ht hs hS hj hm
  have h₁ : missCost A κ (l+d) n p z.k J m z.B z.U ≤ (A+midC δ C D+3)*rateV n := by
    have hy := mul_le_mul (mul_le_mul_of_nonneg_left (h.depth.trans hu) ha.le)
      (bridge_one (l+d)) (Bridge.decay_pos _).le (mul_pos ha hr').le
    unfold missCost
    linarith only [hy,h₀,hR,h.thin,hu]
  have h₂ := h.large (l+d) hS
  obtain ⟨h₃,h₄⟩ := h.run l hcl.first (by have := hcl.lle; have := hcl.small; omega)
  have h₅ := (block_bound hv hn hw.le hr).trans
    (mul_le_mul_of_nonneg_left ((loss_unit hn).trans hu) (by positivity))
  have h₆ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*volume cs by positivity)
  have h₇ := mul_le_mul (show (cs.length:ℝ) ≤ r by exact_mod_cast hr)
    (hi.trans (mul_le_mul_of_nonneg_left hu hw.le)) (show 0 ≤ small δ n by unfold small; positivity)
    (Nat.cast_nonneg _)
  have hpow : (3:ℝ)^cs.length+1 ≤ 3^r+1 := by gcongr; norm_num
  have h₈ := mul_le_mul_of_nonneg_right (mul_le_mul
    ((add_le_add h₂ h₃).trans (show unit n+2*unit n ≤ 3*rateV n by linarith only [hu]))
    hpow (by positivity) (by positivity)) hw.le
  have h₉ := mul_le_mul_of_nonneg_right (mul_le_mul
    (h₄.trans (mul_le_mul_of_nonneg_left hu (by norm_num))) hpow
    (by positivity) (by positivity)) hw.le
  unfold finitePrice totalC
  linarith only [h₅,h₆,h₇,h₈,h₉]
end Scale

end
end Collatz.B2
