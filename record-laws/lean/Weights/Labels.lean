module

public import Weights.CountLower

/-! The full count, both series and both critical tails, at a real cutoff. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
open Bridge (decay decay_pos)
variable {N : ℕ} {Y : ℝ}

namespace Cut

lemma pos (h : Cut N Y) : 0 < Y := lt_of_lt_of_le (by positivity) h.lo
lemma root (h : Cut N Y) : 0 < √(log Y) := by linarith only [h.left,rt_pos N]

def constant := B2.Band.entropyScale 1*8
lemma const_pos : 0 < constant := mul_pos (B2.Band.entropy_pos _) (by norm_num)

lemma compare (h : Cut N Y) :
    countScale Y ≤ constant * B2.Band.size N ∧ B2.Band.size (N+1) ≤ constant * countScale Y := by
  have hp := h.pos
  have hr := h.root
  have hn := rt_pos N
  have h₁ := B2.Band.entropy_pos 1
  have h₂ := B2.Band.entropy_pos N
  have hu : Y ^ theta ≤ B2.Band.entropyScale N * B2.Band.entropyScale 1 := by
    rw [← entropy_add,E_power]
    exact rpow_le_rpow hp.le h.hi theta_pos.le
  have hl : B2.Band.entropyScale N ≤ Y ^ theta := by
    rw [E_power]
    exact rpow_le_rpow (by positivity) h.lo theta_pos.le
  constructor
  · rw [countScale,constant,B2.Band.size,Bridge.decay,← div_eq_mul_one_div,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul hu (pow_le_pow_left₀ hn.le h.left 3) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left (B2.decay_antitone (Nat.le_succ N))
    (B2.Band.entropy_pos (N+1)).le).trans
  rw [entropy_add,Bridge.decay,← div_eq_mul_one_div,constant,countScale,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hl h₁.le)
    (pow_le_pow_left₀ hr.le h.right 3) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma roots (h : Cut N Y) : (√(log Y))⁻¹ ≤ 2*(rt N)⁻¹ ∧ (rt N)⁻¹ ≤ 2*(√(log Y))⁻¹ := by
  rw [← one_div,← div_eq_mul_inv,← one_div,← div_eq_mul_one_div,
    div_le_div_iff₀ h.root (rt_pos _),div_le_div_iff₀ (rt_pos _) h.root,one_mul,one_mul]
  exact ⟨h.left,h.right⟩

end Cut

theorem many_heavy : ∃ l : ℝ, 0 < l ∧ ∀ᶠ Y : ℝ in atTop,
    l*countScale Y ≤ ((heavy Y).card:ℝ) := by
  obtain ⟨l,hl,h⟩ := count_lower
  have hp := Cut.const_pos
  refine ⟨l/Cut.constant,by positivity,?_⟩
  filter_upwards [cuts,indexAt_tends.eventually h] with Y hy hh
  apply le_trans _ (hh.trans (Nat.cast_le.mpr (card_le_card (heavy_mono (by positivity) hy.lo))))
  apply (mul_le_mul_of_nonneg_left hy.compare.1 (by positivity : 0 ≤ l/Cut.constant)).trans
  exact le_of_eq (by field_simp)

theorem label_count (cert : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      l*countScale Y ≤ ((heavy Y).card:ℝ) ∧
      (heavy Y).card ≤ (seen Y).card ∧ ((seen Y).card:ℝ) ≤ C*countScale Y := by
  obtain ⟨l,hl,h⟩ := many_heavy
  obtain ⟨C,hC,H⟩ := count_upper cert
  refine ⟨l,C*Cut.constant,hl,mul_pos hC Cut.const_pos,?_⟩
  filter_upwards [cuts,h] with Y hy hh
  refine ⟨hh,card_le_card (filter_subset _ _),?_⟩
  apply (Nat.cast_le.mpr (card_le_card (seen_mono hy.hi))).trans
  rw [mul_assoc]
  exact (H _).trans (mul_le_mul_of_nonneg_left hy.compare.2 hC.le)

theorem critical_tails (cert : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      l*(√(log Y))⁻¹ ≤ seriesTail (topLabel theta) Y ∧
      seriesTail (topLabel theta) Y ≤ seriesTail (invLabel theta) Y ∧
      seriesTail (invLabel theta) Y ≤ C*(√(log Y))⁻¹ := by
  obtain ⟨l,hl,h⟩ := tail_lower cert
  obtain ⟨C,hC,H⟩ := tail_upper cert
  refine ⟨l/2,C*2,by positivity,by positivity,?_⟩
  filter_upwards [cuts,indexAt_tends.eventually h] with Y hy hh
  refine ⟨?_,tail_compare cert _,?_⟩
  · apply le_trans _ (hh _ hy.hi)
    exact (mul_le_mul_of_nonneg_left hy.roots.1 (by positivity : 0 ≤ l/2)).trans_eq (by ring)
  rw [mul_assoc]
  exact (H _ _ hy.lo).trans (mul_le_mul_of_nonneg_left hy.roots.2 hC.le)

end
end Collatz.Weights
