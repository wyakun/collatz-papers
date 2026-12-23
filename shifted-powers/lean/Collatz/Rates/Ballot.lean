module

public import Collatz.Rates.Barrier
public import Collatz.Rates.Blocks

/-!
# An upper bound for a constrained bridge

The outer blocks test survival from opposite ends. The fixed endpoint
pins down the count in the middle.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {q a b e : ℝ} {n m i : ℕ}

lemma above_left (u : Bits m) (v : Bits n) (h : Above q e a (Fin.append u v)) :
    Above q e a u := by
  intro i hi
  have hh := h i (by omega)
  rwa [height,ones_append_left u v hi] at hh

lemma height_append (u : Bits m) (v : Bits n) (hi : i ≤ n) :
    height q e (Fin.append u v) (m+i) = height q e u m + height q e v i := by
  unfold height
  rw [ones_append_right _ _ hi]
  unfold count
  push_cast
  ring

lemma height_rev (w : Bits n) (hi : i ≤ n) :
    height q (-e) (revBits w) i = height q e w (n-i) - height q e w n := by
  have hh : (ones (revBits w) i:ℝ) + ones w (n-i) = ones w n := by
    exact_mod_cast ones_rev w hi
  unfold height
  rw [Nat.cast_sub hi,← hh]
  ring

lemma above_right (u : Bits m) (v : Bits n) (h : Above q e a (Fin.append u v)) :
    Above q (-e) (a+height q e (Fin.append u v) (m+n)) (revBits v) := by
  intro i hi
  rw [height_rev _ hi,height_append _ _ le_rfl]
  have hh := h (m+(n-i)) (by omega)
  rw [height_append u v (by omega)] at hh
  linarith

def Bridge (q a b : ℝ) (w : Bits n) : Prop :=
  Above q 1 a w ∧ a + height q 1 w n = b

private lemma edges {l : ℕ} (u : Bits m) (v : Bits l) (w : Bits m)
    (h : Bridge q a b (Fin.append u (Fin.append v w))) :
    Above q 1 a u ∧ Above q (-1) b (revBits w) := by
  refine ⟨above_left u _ h.1, ?_⟩
  have hv : Above q 1 (a+height q 1 u m) (Fin.append v w) := by
    intro i hi
    have hh := h.1 (m+i) (by omega)
    rwa [height_append _ _ hi,← add_assoc] at hh
  have hb := h.2
  rw [height_append _ _ le_rfl,← add_assoc] at hb
  rw [← hb]
  exact above_right v w hv

private lemma middle {l : ℕ} (hq : Bias q) (a b : ℝ) (u w : Bits m) :
    prob q (fun v : Bits l => Bridge q a b (Fin.append u (Fin.append v w))) ≤
      1 / varBit q / rt l := by
  by_cases h : ∃ v : Bits l, Bridge q a b (Fin.append u (Fin.append v w))
  · obtain ⟨v,hv⟩ := h
    refine le_trans ?_ ((le_div_iff₀ (rt_pos l)).mpr (atom_upper hq l (count v)))
    apply prob_mono hq
    intro x hx
    have hh := hx.2.trans hv.2.symm
    simp only [height,one_mul,add_right_inj,sub_left_inj,Nat.cast_inj] at hh
    change count (Fin.append u (Fin.append x w)) = count (Fin.append u (Fin.append v w)) at hh
    simpa only [count_append,add_right_inj,add_left_inj] using hh
  rw [prob_empty q (not_exists.mp h)]
  exact div_nonneg (div_nonneg zero_le_one (varBit_pos hq).le) (rt_pos l).le

private lemma ballot_blocks {l : ℕ} (hq : Bias q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ≤ l) :
    prob q (fun w : Bits (m+(l+m)) => Bridge q a b w) * (rt m)^3 ≤
      9 * (a+1)*(b+1) / varBit q^3 := by
  have hv := varBit_pos hq
  have hr := rt_pos m
  have hl := rt_pos l
  have h1 := three_blocks (a := m) (b := l) (c := m) hq
    (show 0 ≤ 1/varBit q/rt l by positivity)
    (P := fun w => Bridge q a b w) (A := Above q 1 a)
    (C := fun w => Above q (-1) b (revBits w)) edges (middle hq a b)
  rw [prob_rev q (Above q (-1) b)] at h1
  have h2 := stay_upper hq (show (1:ℝ)^2 = 1 by norm_num) ha m
  have h3 := stay_upper hq (show (-1:ℝ)^2 = 1 by norm_num) hb m
  have h4 := mul_nonneg (prob_nonneg (n := m) hq (Above q 1 a)) hr.le
  have h5 := mul_nonneg (prob_nonneg (n := m) hq (Above q (-1) b)) hr.le
  change _ ≤ 1 / varBit q / rt l * stay q 1 a m * stay q (-1) b m at h1
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (pow_pos hr 3).le
    _ = (1/varBit q/rt l * rt m) * (stay q 1 a m * rt m) * (stay q (-1) b m * rt m) := by ring
    _ ≤ (1/varBit q) * (3*(a+1)/varBit q) * (3*(b+1)/varBit q) := by
      have h0 : 1 / varBit q / rt l * rt m ≤ 1 / varBit q := by
        calc
          _ ≤ 1/varBit q/rt l * rt l := mul_le_mul_of_nonneg_left (rt_mono hm) (by positivity)
          _ = _ := div_mul_cancel₀ _ hl.ne'
      exact mul_le_mul (mul_le_mul h0 h2 h4 (by positivity)) h3 h5 (by positivity)
    _ = _ := by ring

/-- The estimate includes n = 0. The length scale is √(n+1). -/
theorem ballot (hq : Bias q) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    prob q (fun w : Bits n => Bridge q a b w) * (rt n)^3 ≤
      72 * (a+1)*(b+1) / varBit q^3 := by
  let m := n/3
  let l := n-2*m
  have hm : m ≤ l := by unfold l m; omega
  have he : n = m+(l+m) := by unfold l m; omega
  have hh := ballot_blocks hq ha hb hm
  rw [← he] at hh
  have hs : rt n ≤ 2*rt m := by
    have hn : (n:ℝ)+1 ≤ 4*((m:ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 4*(m+1) by unfold m; omega)
    nlinarith [rt_pos m,rt_sq m,rt_sq n]
  calc
    _ ≤ prob q (fun w : Bits n => Bridge q a b w) * (2*rt m)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rt_pos n).le hs 3) (prob_nonneg hq _)
    _ ≤ _ := by rw [div_eq_mul_inv] at hh ⊢; linarith only [hh]

end Collatz.Rates
