module

public import Weights.MomentGen
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Negative drift at bit times. A fractional moment of the affine process. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2

structure Down (q d : ℝ) : Prop where
  bias : Bias q
  expn : Bias d
  drift : mg q (d*log 3) < 1

variable {q d h : ℝ}

lemma descending (hq : Bias q) (hi : q < Rates.slope) : ∃ d, Down q d := by
  have ht := mg_small (e := 1) (q := q) (by linarith)
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, Down q (t/log 3) := by
    filter_upwards [ht, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds log3pos), self_mem_nhdsWithin]
      with t hm hl hp
    refine ⟨hq,⟨div_pos hp log3pos,(div_lt_one log3pos).mpr hl⟩,?_⟩
    rw [div_mul_cancel₀ _ log3pos.ne']
    simpa only [one_mul] using hm
  obtain ⟨t,he⟩ := hu.exists
  exact ⟨_,he⟩

namespace Down

def avg (q d h : ℝ) (n : ℕ) := E q (fun w : Bits n => flow h w n ^ d)

lemma one (H : Down q d) (hh : 0 ≤ h) :
    avg q d h 1 ≤ mg q (d*log 3)*h^d + 1 := by
  have he := mg_cost q (d*log 3) 1
  rw [pow_one] at he
  rw [avg,← he,mul_comm _ (h^d),← E_mul,← E_const (n := 1) q 1,← E_add]
  apply E_mono H.bias
  intro w
  have hx := input_bounds w 0
  have hm := multiplier w (show 0 < 1 from Nat.zero_lt_one)
  simp only [level,height_zero,sub_zero] at hm
  have hv : flow h w 1 = h*exp (log 3*level w 1)+input w 0/2 := by
    rw [flow,flow,level,hm]
    ring
  rw [hv]
  apply (Real.rpow_add_le_add_rpow (by positivity) (by linarith [hx.1]) H.expn.1.le H.expn.2.le).trans
  rw [Real.mul_rpow hh (exp_pos _).le,← Real.exp_mul]
  apply add_le_add _ (Real.rpow_le_one (by linarith [hx.1]) (by linarith [hx.2]) H.expn.1.le)
  exact le_of_eq (by rw [show log 3*level w 1*d = d*log 3*level w 1 by ring])

lemma step (H : Down q d) (hh : 0 ≤ h) (n : ℕ) :
    avg q d h (n+1) ≤ mg q (d*log 3)*avg q d h n + 1 := by
  rw [avg,E_append n 1]
  apply le_trans (b := E q (fun w : Bits n => mg q (d*log 3)*flow h w n^d + 1))
  · apply E_mono H.bias
    intro w
    simp only [flow_right _ _ le_rfl]
    exact H.one (flow_nn hh w _)
  rw [E_add,E_mul,E_const,avg]

def pad (q d : ℝ) := 1/(1-mg q (d*log 3))

lemma pad_pos (H : Down q d) : 0 < pad q d :=
  div_pos zero_lt_one (sub_pos.mpr H.drift)

lemma avg_bound (H : Down q d) (hh : 0 ≤ h) (n : ℕ) :
    avg q d h n ≤ h^d + pad q d := by
  induction n with
  | zero => simpa only [avg,flow,E_const] using le_add_of_nonneg_right (a := h^d) H.pad_pos.le
  | succ n ih =>
    have he : pad q d*(1-mg q (d*log 3))=1 := div_mul_cancel₀ _ (sub_pos.mpr H.drift).ne'
    have hp := mg_pos H.bias (d*log 3)
    linarith only [H.step hh n,mul_le_mul_of_nonneg_left ih hp.le,he,
      mul_le_mul_of_nonneg_left H.drift.le (Real.rpow_nonneg hh d)]

lemma contract (H : Down q d) (hh : 0 ≤ h) (n : ℕ) :
    avg q d h (n+1) ≤ mg q (d*log 3)*h^d + pad q d := by
  have he : pad q d*(1-mg q (d*log 3))=1 := div_mul_cancel₀ _ (sub_pos.mpr H.drift).ne'
  linarith only [H.step hh n,he,mul_le_mul_of_nonneg_left (H.avg_bound hh n) (mg_pos H.bias (d*log 3)).le]

end Down

end
end Collatz.Weights
