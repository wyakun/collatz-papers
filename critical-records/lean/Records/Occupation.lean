module

public import Records.Crossing

/-! An exponentially weighted visit at a prescribed time before a first downcrossing. Both sides use the actual ballot law. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Collatz.Bridge (decay decay_pos)
open Real

variable {n m j : ℕ} {R : ℝ}

def binWeight (l : ℕ) := ((l:ℝ)+3)^2 * ((1:ℝ)/3)^l

lemma binWeight_pos (l : ℕ) : 0 < binWeight l := by unfold binWeight; positivity

lemma bin_summable : Summable binWeight := by
  have h : ‖(1:ℝ)/3‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (by norm_num)]; norm_num
  have ha := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have hb := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have hc := summable_geometric_of_norm_lt_one h
  apply ((ha.add (hb.mul_left 6)).add (hc.mul_left 9)).congr
  intro n
  simp only [binWeight]
  ring

def visits := ∑' i, binWeight i

lemma visits_pos : 0 < visits := bin_summable.tsum_pos (fun i => (binWeight_pos i).le) 0 (binWeight_pos 0)

def bin (R : ℝ) (w : Bits m) := ⌊R + level w m⌋₊

def early (R : ℝ) (l : ℕ) (w : Bits m) := Above slope 1 R w ∧ bin R w = l

lemma early_bounds {w : Bits m} {l : ℕ} (h : early R l w) :
    (l:ℝ) ≤ R + level w m ∧ R + level w m < (l:ℝ)+1 := by
  rw [← h.2]
  exact ⟨Nat.floor_le (h.1 m le_rfl),Nat.lt_floor_add_one _⟩

lemma drop_split (a : Bits m) (b : Bits n) (h : dropAt R (Fin.append a b)) (hn : 0 < n) :
    Above slope 1 R a ∧ dropAt (R+level a m) b := by
  constructor
  · intro j hj
    have ht := h.2 j (by omega)
    rw [level_left a b hj] at ht
    change 0 ≤ R + level a j
    linarith
  constructor
  · have ht := h.1
    rw [level_right a b le_rfl] at ht
    linarith
  intro j hj
  have ht := h.2 (m+j) (by omega)
  rw [level_right a b hj.le] at ht
  linarith

def visit (R : ℝ) (j : ℕ) (w : Bits n) :=
  if dropAt R w then exp (log 3 * (level w n-level w j)) else 0

lemma discount {a : Bits m} {b : Bits n} {l : ℕ} (he : early R l a)
    (h : dropAt R (Fin.append a b)) :
    visit R m (Fin.append a b) ≤ ((1:ℝ)/3)^l := by
  rw [visit,ite_eq_left h,level_left a b le_rfl,
    show (1:ℝ)/3=exp (-log 3) by rw [Real.exp_neg,exp_log (by norm_num : (0:ℝ)<3),one_div],
    ← Real.exp_nat_mul,Real.exp_le_exp]
  have ht : level (Fin.append a b) (m+n)-level a m ≤ -(l:ℝ) := by
    linarith only [h.1,(early_bounds he).1]
  linarith only [mul_le_mul_of_nonneg_left ht (log_pos (by norm_num : (1:ℝ)<3)).le]

lemma visit_barrier (a : Bits m) (hn : 0 < n) (l : ℕ) :
    E slope (fun b : Bits n => if bin R a=l then visit R m (Fin.append a b) else 0) ≤
      ((1:ℝ)/3)^l * (constantB*((l:ℝ)+3)*2*decay n) *
        (if early R l a then 1 else 0) := by
  by_cases ha : early R l a
  · have ht := early_bounds ha
    rw [ite_eq_left ha,mul_one]
    have hp := drop_cost (show 0 ≤ R + level a m from ha.1 m le_rfl) n
    have hh : prob slope (dropAt (R + level a m) (n := n)) ≤ constantB*((l:ℝ)+3)*2*decay n := by
      apply hp.trans
      have hca := constantB_pos
      have hda := decay_pos n
      rw [zero_add]
      gcongr constantB * ?_ * 2 * decay n
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (1/3:ℝ)^l))
    rw [prob,← E_mul]
    apply E_mono slope_bias
    intro b
    rw [ite_eq_left ha.2]
    by_cases h : dropAt R (Fin.append a b)
    · simp only [(drop_split a b h hn).2,ite_true,mul_one]
      exact discount ha h
    rw [visit,ite_eq_right h]
    split <;> simp
  rw [ite_eq_right ha,mul_zero,← E_const (n := n) slope 0]
  apply E_mono slope_bias
  intro b
  by_cases hb : bin R a = l
  · have hx : ¬ dropAt R (Fin.append a b) := fun hh => ha ⟨(drop_split a b hh hn).1,hb⟩
    simp [hb,visit,hx]
  simp [hb]

def visitFactor (R : ℝ) (m n : ℕ) :=
  2*constantB^2*(R+1)*decay m*decay n

lemma visit_bin (hR : 0 ≤ R) (hn : 0 < n) (l : ℕ) :
    E slope (fun a : Bits m => E slope (fun b : Bits n =>
      if bin R a=l then visit R m (Fin.append a b) else 0)) ≤ visitFactor R m n * binWeight l := by
  have hu := unit_cost hR (Nat.cast_nonneg (α := ℝ) l) (early R l (m := m))
    (fun _ h => ⟨h.1,early_bounds h⟩)
  have hc := constantB_pos
  have hm := decay_pos m
  have hv := decay_pos n
  have k : 0 ≤ ((1:ℝ)/3)^l * (constantB*((l:ℝ)+3)*2*decay n) := by positivity
  apply (E_mono slope_bias (fun a : Bits m => visit_barrier (R := R) a hn l)).trans
  rw [E_mul]
  apply (mul_le_mul_of_nonneg_left hu k).trans
  have hb : (l:ℝ)+2 ≤ l+3 := by linarith
  unfold visitFactor binWeight
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    hb (by positivity : 0 ≤ constantB*(R+1))) hm.le) k).trans
  exact le_of_eq (by ring)

theorem visit_bound (hR : 0 ≤ R) (hj : j < n) :
    E slope (visit (n := n) R j) ≤ visitFactor R j (n-j) * visits := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj.le
  have hk : 0 < k := by omega
  rw [Nat.add_sub_cancel_left,E_append]
  let I := (univ : Finset (Bits j)).image (bin R)
  have eq (a : Bits j) (b : Bits k) :
      visit R j (Fin.append a b) = ∑ l ∈ I,
        if bin R a=l then visit R j (Fin.append a b) else 0 := by
    rw [sum_eq_single_of_mem (bin R a) (mem_image_of_mem _ (mem_univ _))]
    · simp
    intro l _ hl
    simp [Ne.symm hl]
  have eq' := E_congr slope fun (a : Bits j) => E_congr slope (eq a)
  rw [eq']
  let f (l : ℕ) (a : Bits j) (b : Bits k) :=
    if bin R a=l then visit R j (Fin.append a b) else 0
  have he (a : Bits j) := E_sum slope I (fun l b => f l a b)
  have hw := E_congr slope fun a => he a
  apply hw.le.trans
  apply (E_sum slope I (fun l a => E slope (f l a))).le.trans
  have hc := constantB_pos
  have h₁ := decay_pos j
  have h₂ := decay_pos k
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (bin_summable.sum_le_tsum I (fun l _ => (binWeight_pos l).le))
      (show 0 ≤ visitFactor R j k by unfold visitFactor; positivity))
  rw [mul_sum]
  exact sum_le_sum fun l _ => visit_bin hR hk l

end
end Collatz.B2
