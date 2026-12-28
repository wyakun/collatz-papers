module

public import Weights.Rivals

/-! Positive drift. Unrestricted endpoint heights and the good fraction of a fixed-length sample. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates B2.Band

namespace Up

variable {q t K H : ℝ} {n S j L : ℕ}

def crowded (H : ℝ) (L : ℕ) (x : Bits S) :=
  Above Rates.slope 1 0 x ∧ H < pot 0 Band.tau (interior L S) x

lemma crowded_bound (h : Up q t) (hH : 0 < H) (L S : ℕ) :
    prob q (crowded H L (S := S)) ≤ tailQ q t L / H := by
  rw [le_div_iff₀ hH,mul_comm,prob,← E_mul]
  apply le_trans _ (h.interior_sum L S)
  let f (j : ℕ) (w : Bits S) := exp (-t*level w j)
  apply le_trans (b := E q (fun w : Bits S => ∑ j ∈ interior L S, f j w))
  · apply E_mono h.bias
    intro x
    split
    · rename_i hx
      rw [mul_one]
      apply hx.2.le.trans
      apply sum_le_sum
      intro j hj
      rw [zero_add]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h.tau.le)
        (by simpa [level] using hx.1 j (interior_le hj)))
    rw [mul_zero]
    exact sum_nonneg fun _ _ => (exp_pos _).le
  rw [E_sum q _ f]
  exact le_of_eq (sum_congr rfl fun _ hj => mg_at _ _ (interior_le hj))

def enough (K : ℝ) (L n : ℕ) (w : Bits S) :=
  Above Rates.slope 1 0 w ∧ (L:ℝ)+2 < level w S ∧
    pot 0 Band.tau (interior 0 S) w ≤ K ∧ pot 0 Band.tau (interior L S) w ≤ 1/4 ∧
    ¬threats K (level w S) L w ∧ n ≤ S

lemma enough_cost (h : Up q t) (hK : 0 < K) (L n : ℕ) :
    prob q (Above Rates.slope 1 0 (n := 2*n)) ≤
      prob q (enough K L n (S := 2*n)) + (tailQ q t 0/K +
        (tailQ q t L/(1/4) + (costQ q t K * tailQ q t L +
          exp (t*(L+2))*(mg q (-t))^(2*n)))) := by
  let A := crowded K 0 (S := 2*n)
  let B := crowded (1/4) L (S := 2*n)
  let C (w : Bits (2*n)) := ∃ y, threats K y L w
  let D (w : Bits (2*n)) := level w (2*n) ≤ (L:ℝ)+2
  let F := enough K L n (S := 2*n)
  have he := prob_pair h.bias F (fun w => A w ∨ B w ∨ C w ∨ D w) (A := Above Rates.slope 1 0) (by
    intro w hw
    by_cases ha : A w
    · exact .inr (.inl ha)
    by_cases hb : B w
    · exact .inr (.inr (.inl hb))
    by_cases hc : C w
    · exact .inr (.inr (.inr (.inl hc)))
    by_cases hd : D w
    · exact .inr (.inr (.inr (.inr hd)))
    exact .inl ⟨hw,lt_of_not_ge hd,le_of_not_gt fun he => ha ⟨hw,he⟩,
      le_of_not_gt fun he => hb ⟨hw,he⟩,fun he => hc ⟨_,he⟩,by omega⟩)
  apply he.trans
  apply add_le_add le_rfl
  apply (prob_pair h.bias A (fun w => B w ∨ C w ∨ D w) (fun _ ha => ha)).trans
  apply add_le_add (h.crowded_bound hK _ _)
  apply (prob_pair h.bias B (fun w => C w ∨ D w) (fun _ hb => hb)).trans
  apply add_le_add (h.crowded_bound (by norm_num) _ _)
  apply (prob_pair h.bias C D (fun _ hc => hc)).trans
  exact add_le_add (h.threats_bound hK.le _ _) (lower_cost h.bias h.pos _ _)

set_option maxHeartbeats 800000 in
lemma enough_bill (h : Up q t) (hl : 0 < L) (hn : 0 < n) (K : ℝ) :
    prob q (enough K L n (S := 2*n)) ≤ bill q K L n (2*n) := by
  let s := (Icc n (2*n)).filter fun j => (L:ℝ)+2 ≤ distance (j+L) (2*n)
  apply le_trans _ (charge h.bias hn hl s fun _ hj =>
    ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩)
  apply union_prob s h.bias (fun j => good K L j (2*n))
  rintro w ⟨hw,he,hp,hp',hr,_⟩
  have hc : (n:ℝ)+L ≤ count w := by
    rw [level_last] at he
    push_cast at he
    nlinarith [slope_bounds.1]
  have hd : n+L ≤ count w := by exact_mod_cast hc
  have hz : distance (count w-L+L) (2*n) = level w (2*n) := by
    rw [Nat.sub_add_cancel (show L ≤ count w by omega),distance,level_last]
  have := count_le w
  refine ⟨count w-L,mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩,?_⟩
  · rw [hz]; exact he.le
  unfold good
  rw [hz]
  exact ⟨⟨hw,rfl⟩,hp,hp',hr⟩

end Up

end
end Collatz.Weights
