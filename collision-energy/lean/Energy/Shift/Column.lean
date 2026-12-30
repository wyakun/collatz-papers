module

public import Energy.Shift.Row

@[expose] public section

/-! The column bound allows mismatches more than their nominal weight.
The last offset selects exactly one of the two parities of a bit pair. -/

namespace Energy.Binary
noncomputable section
open Finset
open scoped Classical

def capRate (c : ℤ) (i j : Bool) : ℝ :=
  if (c%2=0 ↔ i=j) then rate large i j else 0

lemma capRate_nn (c : ℤ) (i j : Bool) : 0 ≤ capRate c i j := by
  rw [capRate]
  split
  · exact rate_nn large_nn _ _
  exact le_rfl

lemma capRate_total (c : ℤ) :
    capRate c false false + capRate c true true +
      (capRate c false true + capRate c true false) = 1 := by
  by_cases h : c%2 = 0 <;> norm_num [capRate,h,rate,large,piBit]

lemma col_bit (n : ℕ) (s r : State)
    (ih : ∀ u, ∑ w ∈ words n, ∑ v ∈ words n, col s u w v ≤ 1)
    (i j : Bool) :
    ∑ w ∈ words n, ∑ v ∈ words n, col s r (w++[i]) (v++[j]) ≤ capRate r.c i j := by
  by_cases he : ∃ t, Edge t i j r
  · obtain ⟨t,ht⟩ := he
    have hp := rate_nn large_nn i j
    rw [capRate,ite_eq_left ht.parity]
    apply le_trans _ (mul_le_of_le_one_right hp (ih t))
    simp only [mul_sum]
    refine sum_le_sum fun w hw => sum_le_sum fun v hv => ?_
    by_cases hx : Track s (w ++ [i]) (v ++ [j]) r
    · have hl := (words_length hw).trans (words_length hv).symm
      obtain ⟨p,hp',hh⟩ := hx.last hl
      have ht' : Track s w v t := (ht.back hp').symm ▸ hh
      rw [col,ite_eq_left hx,col,ite_eq_left ht',score_tail _ _ _ hl]
    rw [col,ite_eq_right hx]
    exact mul_nonneg hp (col_nn s t w v)
  apply le_trans _ (capRate_nn r.c i j)
  apply sum_nonpos
  intro w hw
  apply sum_nonpos
  intro v hv
  have hn : ¬ Track s (w++[i]) (v++[j]) r := by
    intro h
    obtain ⟨t,ht,_⟩ := h.last ((words_length hw).trans (words_length hv).symm)
    exact he ⟨t,ht⟩
  rw [col,ite_eq_right hn]

theorem col_bound (n : ℕ) (s r : State) :
    ∑ w ∈ words n, ∑ v ∈ words n, col s r w v ≤ 1 := by
  induction n generalizing r with
  | zero =>
    simp only [words,sum_singleton,col,score]
    split <;> norm_num
  | succ n ih =>
    rw [paired n lastBit (words_tail n)]
    exact (add_le_add
      (add_le_add (col_bit n s r ih false false) (col_bit n s r ih true true))
      (add_le_add (col_bit n s r ih false true) (col_bit n s r ih true false))).trans_eq
      (capRate_total _)

end
end Energy.Binary

/-! Combining the two path estimates. Only paths that end in an
assigned finite set need to be counted with the larger weight. -/

namespace Energy.Binary
noncomputable section
open Finset Filter Topology
open scoped Classical

theorem power_gap : 1 ≤ small * large^100 := by norm_num [small,large]

lemma cover_score (w v : Word) {x : ℝ} (hx : 0 < x) :
    score 1 w v ≤ x^100 * score small w v + x⁻¹ * score large w v := by
  have hs := score_nn zero_le_one w v
  rw [score_factor small w v, score_factor large w v]
  by_cases h : large ^ flips w v ≤ x
  · apply le_add_of_le_of_nonneg _ (by
      exact mul_nonneg (inv_nonneg.mpr hx.le) (mul_nonneg (pow_nonneg large_nn _) hs))
    rw [← mul_assoc]
    apply le_mul_of_one_le_left hs
    have hp := one_le_pow₀ power_gap (n:=flips w v)
    rw [mul_pow,pow_right_comm large 100, mul_comm] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg large_nn _) h _) (pow_nonneg small_nn _))
  apply le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hx.le _)
    (mul_nonneg (pow_nonneg small_nn _) hs))
  rw [← mul_assoc]
  apply le_mul_of_one_le_left hs
  rw [← div_eq_inv_mul]
  exact (one_le_div hx).mpr (le_of_not_ge h)

lemma bound_entry {s : State} {T : Finset State} {w v : Word} {x y : ℝ} (hx : 0 < x)
    (hy : y ≤ score 1 w v) (ht : 0 < y → ∃ r ∈ T, Track s w v r) :
    y ≤ x^100 * row s w v + x⁻¹ * ∑ r ∈ T, col s r w v := by
  by_cases he : 0 < y
  · obtain ⟨r,hr,h⟩ := ht he
    apply (hy.trans (cover_score _ _ hx)).trans
    rw [row,ite_eq_left (show ∃ r, Track s w v r from ⟨r,h⟩)]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hx.le)
    have hp := single_le_sum (s:=T) (fun r _ => col_nn s r w v) hr
    rwa [col,ite_eq_left h] at hp
  exact (le_of_not_gt he).trans (add_nonneg
    (mul_nonneg (pow_nonneg hx.le _) (row_nn _ _ _))
    (mul_nonneg (inv_nonneg.mpr hx.le) (sum_nonneg (fun r _ => col_nn _ _ _ _))))

theorem paired_sum (s : State) (hs : Safe s) (n : ℕ) (T : Finset State)
    (f : Word → Word → ℝ) {x : ℝ} (hx : 0 < x)
    (hf : ∀ w ∈ words n, ∀ v ∈ words n, f w v ≤ score 1 w v)
    (he : ∀ w ∈ words n, ∀ v ∈ words n, 0 < f w v → ∃ r ∈ T, Track s w v r) :
    ∑ w ∈ words n, ∑ v ∈ words n, f w v ≤
      x^100 * (decay^n * pot s) + x⁻¹ * T.card := by
  apply (sum_le_sum fun w hw => sum_le_sum fun v hv =>
    bound_entry hx (hf w hw v hv) (he w hw v hv)).trans
  simp only [sum_add_distrib,← mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left (row_bound n s hs) (pow_nonneg hx.le _))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hx.le)
  have ha (w : Word) :
      ∑ v ∈ words n, ∑ r ∈ T, col s r w v = ∑ r ∈ T, ∑ v ∈ words n, col s r w v := sum_comm
  simp only [ha]
  rw [sum_comm]
  exact (sum_le_sum fun r _ => col_bound n s r).trans_eq (by simp)

lemma threshold : ∃ b : ℝ, 1 < b ∧ (b^4)^100 * decay < 1 := by
  have h : Continuous (fun b : ℝ => (b^4)^100 * decay) := by fun_prop
  have hu : ∀ᶠ x : ℝ in 𝓝[>] 1, (x^4)^100 * decay < 1 :=
    ((h.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (by norm_num [decay]))
  have hh : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact (hh.and hu).exists

end
end Energy.Binary
