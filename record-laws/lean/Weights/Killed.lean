module

public import Weights.Descending

/-! Long zero blocks on a compact interval and fractional drift outside it. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Down
variable {q d h : ℝ} {b : ℕ}

lemma fail_blank (H : Down q d) (R : ℝ) :
    ∃ b : ℕ, ∃ w : ℝ, 0 < w ∧ ∀ h : ℝ, 0 ≤ h → h^d ≤ R →
      prob q (live (1/4) h (n := b+1)) ≤ 1-w := by
  obtain ⟨A,ha,hA⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop H.expn.1).eventually (eventually_ge_atTop R))).exists
  have he := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨b,hb⟩ := (he.eventually (eventually_gt_atTop (4*A))).exists
  let x := blank (b+1)
  refine ⟨b,wt q x,wt_pos H.bias _,fun h hh hr => ?_⟩
  have hu := (Real.rpow_le_rpow_iff hh ha.le H.expn.1).mp (hr.trans hA)
  have hn : ¬ live (1/4) h x := by
    intro hx
    have hv := hx (b+1) (Nat.succ_pos _) le_rfl
    unfold x at hv
    rw [blank_flow le_rfl,le_div_iff₀ (by positivity)] at hv
    change 4*A < 2^(b+1) at hb
    linarith
  rw [le_sub_iff_add_le]
  have hw : prob q (fun y => y = x) = wt q x := by
    rw [prob_sum,sum_eq_single_of_mem x (mem_univ _)]
    · simp
    intro y _ hy; simp [hy]
  rw [← hw]
  apply le_trans _ (prob_le_one H.bias (fun _ : Bits (b+1) => True))
  rw [prob,prob,prob,← E_add]
  apply E_mono H.bias
  intro y
  by_cases hxy : y = x
  · subst y; simp only [hn,ite_false,ite_true,zero_add,le_refl]
  simp only [hxy,ite_false,add_zero,ite_true]
  split <;> norm_num

def V (d C h : ℝ) := C + h^d

theorem killed (H : Down q d) :
    ∃ b : ℕ, ∃ C r : ℝ, 0 < b ∧ 1 ≤ C ∧ Bias r ∧ ∀ h : ℝ, 0 ≤ h →
      E q (fun w : Bits b => if live (1/4) h w then V d C (flow h w b) else 0) ≤
        r * V d C h := by
  let m := mg q (d*log 3)
  have hm : 0 < m := mg_pos H.bias _
  have hm' : m < 1 := H.drift
  let B := pad q d
  have hp : 0 < B := H.pad_pos
  let R := (B+1)/((1-m)/2)
  obtain ⟨b,w,hw,hk⟩ := H.fail_blank R
  let C := (B+1)/w+1
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have hcp : 0 < C := by linarith
  have hw' : B+1 ≤ C*w := (div_le_iff₀ hw).mp (by unfold C; linarith)
  let δ := min ((1-m)/2) (1/C)
  have hd : 0 < δ := lt_min (by linarith) (by positivity)
  have he : δ*C ≤ 1 := (le_div_iff₀ hcp).mp (min_le_right _ _)
  have ht : δ ≤ (1-m)/2 := min_le_left _ _
  refine ⟨b+1,C,1-δ,Nat.succ_pos _,hC,⟨by linarith,by linarith⟩,?_⟩
  intro h hh
  have hh' := Real.rpow_nonneg hh d
  apply le_trans (b := E q (fun x : Bits (b+1) =>
    C * (if live (1/4) h x then 1 else 0) + flow h x (b+1) ^ d))
  · apply E_mono H.bias
    intro x
    split
    · simp [V]
    simp only [mul_zero,zero_add]
    exact Real.rpow_nonneg (flow_nn hh x _) _
  rw [E_add,E_mul]
  change C * prob q (live (1/4) h (n := b+1)) + avg q d h (b+1) ≤ _
  apply le_trans (add_le_add le_rfl (H.contract hh b))
  change _ + (m*h^d+B) ≤ (1-δ)*(C+h^d)
  rcases le_or_gt (h^d) R with hl|hl
  · linarith only [mul_le_mul_of_nonneg_left (hk h hh hl) hcp.le,hw',he,
      mul_le_mul_of_nonneg_right (show m+δ ≤ 1 by linarith) hh']
  have hu := (div_lt_iff₀ (show 0 < (1-m)/2 by linarith)).mp hl
  linarith only [mul_le_mul_of_nonneg_left
    (prob_le_one H.bias (live (1/4) h (n := b+1))) hcp.le,he,
    mul_le_mul_of_nonneg_right ht hh',hu]

end Down

end
end Collatz.Weights
