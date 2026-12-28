module

public import Weights.FreeEnd
public import Weights.CenterLower

/-! Positive survival for each supercritical bias. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2
variable {q t : ℝ}

lemma Up.paid (h : Up q t) :
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ᶠ n in atTop, c ≤ survive q u n := by
  obtain ⟨b,hb,he⟩ := h.reserve
  let K := Up.tailQ q t 0/(b/4)+1
  have hk := h.tail_nn 0
  have hp : 0 < K := by unfold K; positivity
  have hn : Up.tailQ q t 0 / K ≤ b/4 := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < b/4)).mp (by unfold K; linarith)
  have hl : Tendsto (fun L => Up.tailQ q t L/(1/4) + Up.costQ q t K*Up.tailQ q t L)
      atTop (𝓝 0) := by
    simpa using (((Up.tail_zero q t).div_const ((1:ℝ)/4)).add
      ((Up.tail_zero q t).const_mul (Up.costQ q t K)))
  obtain ⟨L,hL,hz⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually (gt_mem_nhds (show (0:ℝ)< b/4 by positivity)))).exists
  have ht : Tendsto (fun n : ℕ => exp (t*(L+2)) * mg q (-t)^(2*n)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mg_pos h.bias _).le h.drift).comp twice_top).const_mul (exp (t*(L+2))))
  suffices ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ᶠ n in atTop, c*1 ≤ survive q u n by simpa
  apply charged_lower h.bias h.hi.le hL (by positivity : 0 < b/4) (by norm_num : (0:ℝ)<1)
    (fun _ => 1) (fun _ => zero_le_one) (K := K)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)< b/4 by positivity)),
    eventually_gt_atTop 0] with n hw h₀
  refine ⟨?_,by simpa using survive_le h.bias h₀ (le_refl (0:ℝ))⟩
  have hf := (he (2*n) (by omega)).trans (h.enough_cost hp L n)
  have hd := h.enough_bill hL h₀ K
  linarith only [hz,hn,hw,hf,hd]

theorem positive_survival (hq : Bias q) (hi : Rates.slope < q) :
    ∃ u : ℝ, 0 < u ∧ 0 < (coins hq).real (remains u)/q := by
  obtain ⟨t,h⟩ := ascending hq hi
  obtain ⟨u,c,hu,hc,he⟩ := h.paid
  exact ⟨u,hu,hc.trans_le (ge_of_tendsto (survive_tends hq hu.le) he)⟩

end
end Collatz.Weights
