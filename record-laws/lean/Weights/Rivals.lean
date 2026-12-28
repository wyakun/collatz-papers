module

public import Weights.Ascending
public import Weights.Charge

/-! Summing over all terminal heights before estimating the cost of a competitor. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates B2.Band

namespace Up
variable {q t K : ℝ} {S j m : ℕ}

def im (d r : ℕ) (Δ : ℤ) (x : Bits (d+r)) := ∃ w : Bits d, subRel Δ x w

lemma im_cost (hq : Bias q) (d r : ℕ) (Δ : ℤ) :
    prob q (im d r Δ) ≤ (1-q)^r := by
  suffices prob q (im d r Δ) ≤ (1-q)^r * prob q (fun _ : Bits d => True) by simpa [prob_true]
  apply compareWeights hq _ _ (subRel Δ) _ (pow_nonneg hq.compl.1.le _)
  · rintro x ⟨w,hw⟩
    exact ⟨w,trivial,hw⟩
  · intro x y w _ _ hx hy
    apply num_injective (hx.1.trans hy.1.symm)
    exact_mod_cast hx.2.trans hy.2.symm
  intro x w _ _ h
  have he : d+r-count w = r+(d-count w) := by have := count_le w; omega
  rw [wt,h.1,he,pow_add,wt]
  exact le_of_eq (by ring)

lemma rival_bound (h : Up q t) (hK : 0 ≤ K) (j d r : ℕ) :
    prob q (fun x : Bits (j+(d+r)) => ∃ y, rival K y j d x) ≤
      (2*K+5)*(mg q (-t))^j*(ratioShift q t)^r := by
  apply le_trans (prob_blocks h.bias (fun u => level u j ≤ r)
    (fun v => ∃ Δ ∈ shifts K r, im d r Δ v) ?_)
  · apply (mul_le_mul (lower_cost h.bias h.pos _ j)
      ((flat_union h.bias _ _ (fun Δ _ => im_cost h.bias d r Δ)).trans
      (mul_le_mul_of_nonneg_right (shifts_card hK r) (pow_nonneg h.bias.compl.1.le r)))
      (prob_nonneg h.bias _) (mul_nonneg (exp_pos _).le (pow_nonneg (mg_pos h.bias _).le _))).trans
    unfold ratioShift
    rw [mul_pow,mul_pow,← exp_nat_mul,mul_comm (r:ℝ) t]
    exact le_of_eq (by ring)
  rintro u v ⟨y,hv⟩
  obtain ⟨hu,Δ,hΔ,w,_,hw⟩ := rival_image hK hv
  exact ⟨hu.2,Δ,hΔ,w,hw⟩

def costQ (q t K : ℝ) := (2*K+5)*∑' r : ℕ, ratioShift q t ^ r

lemma costQ_nn (h : Up q t) (hK : 0 ≤ K) : 0 ≤ costQ q t K :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => pow_nonneg h.ratio_pos.le _)

lemma threat_bound (h : Up q t) (hK : 0 ≤ K) (hj : j ≤ S) :
    prob q (fun x : Bits S => ∃ y, threat K y j x) ≤ costQ q t K * (mg q (-t))^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  let P (r : ℕ) (x : Bits (j+m)) := ∃ y, rival K y j (m-r) x
  apply le_trans (union_prob (range (m+1)) h.bias P ?_)
  · have hm := mg_pos h.bias (-t)
    have hs := summable_geometric_of_lt_one h.ratio_pos.le h.shift
    unfold costQ
    rw [mul_right_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range (m+1))
      (fun _ _ => pow_nonneg h.ratio_pos.le _)) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hr))
    unfold P
    rw [Nat.add_sub_cancel_left,Nat.add_comm r d]
    exact h.rival_bound hK _ _ _
  rintro x ⟨y,d,hd⟩
  have he := rival_length hd (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at he
  exact ⟨m-d,mem_range.mpr (by omega),y,by rwa [Nat.sub_sub_self he]⟩

def tailQ (q t : ℝ) (L : ℕ) := ∑' j : ℕ, mg q (-t)^(j+L)

lemma tail_nn (h : Up q t) (L : ℕ) : 0 ≤ tailQ q t L :=
  tsum_nonneg fun _ => pow_nonneg (mg_pos h.bias _).le _

lemma tail_zero (q t : ℝ) : Tendsto (tailQ q t) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun i => mg q (-t)^i)

lemma interior_sum (h : Up q t) (L S : ℕ) :
    ∑ j ∈ interior L S, mg q (-t)^j ≤ tailQ q t L := by
  have hm := mg_pos h.bias (-t)
  have hs := summable_geometric_of_lt_one hm.le h.drift
  have he := truncate_sum hs (fun _ => pow_nonneg hm.le _) (interior L S) L
  rwa [filter_true_of_mem (fun _ hj => (mem_filter.mp hj).2.1)] at he

lemma threats_bound (h : Up q t) (hK : 0 ≤ K) (L S : ℕ) :
    prob q (fun x : Bits S => ∃ y, threats K y L x) ≤ costQ q t K * tailQ q t L := by
  apply le_trans (union_prob (interior L S) h.bias (fun j x => ∃ y, threat K y j x)
    (fun x ⟨y,j,hj,hx⟩ => ⟨j,hj,y,hx⟩))
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.interior_sum L S) (h.costQ_nn hK))
  rw [mul_sum]
  exact sum_le_sum fun _ hj => h.threat_bound hK (interior_le hj)

end Up

end
end Collatz.Weights
