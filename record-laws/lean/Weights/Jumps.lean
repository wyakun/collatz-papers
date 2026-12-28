module

public import Weights.Left

/-! Moments of the unnormalised intercept increments over a full ternary period. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
variable {n x : ℕ} {s c : ℝ} {f : ℕ → ℝ}

def jumpMoment (s : ℝ) (n : ℕ) := (∑ y ∈ rows n, jump n y ^ s) / (3:ℝ)^n
def jumpScale (s : ℝ) (n : ℕ) := (3:ℝ)^((s-1)*n)
def marked (s : ℝ) (n : ℕ) :=
  ∑ x ∈ labels n, price s ^ dur n x * (Histories.margin n x)^s

lemma jumpScale_eq (s : ℝ) (n : ℕ) : jumpScale s n = ((3:ℝ)^n)^s/3^n := by
  rw [jumpScale,mul_comm,rpow_natCast_mul (by norm_num : (0:ℝ)≤3),
    rpow_sub (by positivity),rpow_one]

theorem jump_factor (hs : 0 < s) (n : ℕ) :
    jumpMoment s n = jumpScale s n * marked s n := by
  have he : ∑ y ∈ rows n, jump n y ^ s = ∑ y ∈ Histories.active n, jump n y ^ s := by
    symm
    exact sum_subset (active_subset n) fun y hy ha => by
      rw [jump_inactive hy ha,zero_rpow hs.ne']
  rw [jumpMoment,he,reindex,jumpScale_eq,div_mul_eq_mul_div,marked,mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hw := (mem_labels.mp hx).1
  have hm := (margin_bounds hw).1
  have hj : jump n (U^[n] x) = Histories.gain n x * Histories.margin n x := by
    rw [Histories.margin,ite_eq_left hw,mul_div_cancel₀ _ (Histories.gain_pos _ _).ne']
  rw [hj,mul_rpow (Histories.gain_pos _ _).le hm.le,Histories.gain,
    div_rpow (by positivity) (by positivity),← clock_price,rpow_neg (by positivity)]
  ring

lemma marked_bounds (hs : 0 < s) (hc : 0 < c) (n : ℕ) :
    c^s * Z s c n ≤ marked s n ∧ marked s n ≤ Z s 0 n := by
  constructor
  · rw [Z,mul_sum,marked]
    have ht : selected n c ⊆ labels n := filter_subset _ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht
      (f := fun x => price s ^ dur n x * Histories.margin n x ^ s)
      fun x hx _ => mul_nonneg (price_nn _ _) (rpow_nonneg
        (margin_bounds (mem_labels.mp hx).1).1.le _))
    apply sum_le_sum
    intro x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hc.le (mem_selected.mp hx).2 hs.le)
      (price_nn _ _)
  rw [Z,selected_zero,marked]
  apply sum_le_sum
  intro x hx
  have h := margin_bounds (mem_labels.mp hx).1
  exact mul_le_of_le_one_right (price_nn _ _) (rpow_le_one h.1.le
    (h.2.trans (by norm_num)) hs.le)

theorem Law.jumps (h : Law s f) (hs : 0 < s) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ n in atTop,
      l*(jumpScale s n*f n) ≤ jumpMoment s n ∧ jumpMoment s n ≤ C*(jumpScale s n*f n) := by
  obtain ⟨u,l,C,hu,hl,hC,H⟩ := h
  refine ⟨u^s*l,C,by positivity,hC,?_⟩
  filter_upwards [H] with n hn
  rw [jump_factor hs]
  obtain ⟨ht,hb⟩ := marked_bounds hs hu n
  have hp : 0 ≤ jumpScale s n := by unfold jumpScale; positivity
  constructor
  · have hv := (mul_le_mul_of_nonneg_left hn.1.1 (by positivity : 0 ≤ u^s)).trans ht
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hv hp)
  exact (mul_le_mul_of_nonneg_left (hb.trans hn.1.2.2) hp).trans_eq (by ring)

lemma cancellation (s : ℝ) (n : ℕ) :
    jumpScale s n * orderAt s n = orderAt 1 n := by
  rw [orderAt,orderAt,scale_rpow,scale_rpow,jumpScale,← mul_assoc,
    ← rpow_add (by norm_num : (0:ℝ)<3)]
  congr 2
  ring

lemma mean_eq (n : ℕ) : jumpMoment 1 n = meanJump n := by
  simp [jumpMoment,mean_full]

end
end Collatz.Weights
