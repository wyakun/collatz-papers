module

public import Records.Block

/-! Successive terminal segments in reverse chronological order. At a fixed
last count all earlier tests lose their dependence on the last letters.
Summing the price with its binomial mass avoids any power of the length. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Filter Finset Classical
open GapLaw (radius radius_pos)

noncomputable section

def cell (cs : List Cut) (n C : ℕ) : Prop := ∀ i ∈ cs, i.hit n C

def volume (cs : List Cut) : ℝ := (cs.map Cut.width).prod

def cost (cs : List Cut) : ℝ := 3^cs.length * volume cs

lemma cost_cons (i : Cut) (cs : List Cut) :
    cost (i :: cs) = 3*i.width * cost cs := by
  simp only [cost,volume,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
  ring

/-- u bits have been read, and the effective number of ones before
the remaining word is a. The first list entry is the last cut.
The final cut may extend p places beyond the word. -/
inductive Fits (B v : ℝ) (D u a : ℕ) : ℕ → List Cut → Prop
  | nil (l : ℕ) : Fits B v D u a l []
  | tail {m t : ℕ} {cs : List Cut} (prev : Fits B v D u a m cs)
    (old : ∀ j ∈ cs, j.b ≤ u+m) : Fits B v D u a (m+t) cs
  | step {m d p : ℕ} {i : Cut} {cs : List Cut}
    (prev : Fits B v D u a m cs)
    (old : ∀ j ∈ cs, j.b ≤ u+m)
    (endpt : i.b = u+m+d+p)
    (long : D ≤ d) (pos : 0 < d)
    (h : ((a+m+i.h:ℕ):ℝ) ≤ B*d) (after : (p:ℝ) ≤ B*d)
    (low : 1/radius v d ≤ i.width) (high : i.width ≤ 1)
    (tail : rare d ≤ i.width) : Fits B v D u a (m+d) (i :: cs)

lemma Fits.cost_nonneg {B v : ℝ} {D u a L : ℕ} {cs : List Cut}
    (h : Fits B v D u a L cs) : 0 ≤ cost cs := by
  induction h with
  | nil => simp [cost,volume]
  | tail _ _ ih => exact ih
  | @step m d p i cs _ _ _ _ _ _ _ hl _ _ ih =>
    rw [cost_cons]
    have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
    positivity

lemma split_last {m d : ℕ} (P : Bits (m+d) → Prop) :
    prob slope P =
    ∑ s ∈ range (d+1), E slope (fun x : Bits m =>
      prob slope (fun y : Bits d => count y = s ∧ P (Fin.append x y))) := by
  unfold prob
  rw [E_append, ← E_sum]
  apply E_congr
  intro x
  rw [← E_sum]
  apply E_congr
  intro y
  rw [sum_eq_single_of_mem (count y) (mem_range.mpr (Nat.lt_succ_of_le (count_le y)))]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

def tested {l : ℕ} (cs : List Cut) (u a c k D : ℕ) (x : Bits l) :=
  count x = k ∧ cell cs (a+k+c) (D + N u * M c * num x)

lemma peel_identity {m d s : ℕ} (x : Bits m) (y : Bits d) (hy : count y = s)
    (D u c : ℕ) :
    D + N u * M c * num (Fin.append x y) =
      (D + N u * M (s+c) * num x) + N (u+m) * M c * num y := by
  rw [num_append,hy,M_add,N_add]
  ring

theorem before_tail {m d s : ℕ} (x : Bits m) (y : Bits d) (hy : count y = s)
    {cs : List Cut} {u a c k D : ℕ}
    (old : ∀ j ∈ cs, j.b ≤ u+m)
    (hw : tested cs u a c k D (Fin.append x y)) :
    tested cs u a (s+c) (k-s) D x := by
  obtain ⟨h,hc⟩ := hw
  rw [count_append,hy] at h
  refine ⟨by omega,?_⟩
  intro j hj
  have he := hc j hj
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (old j hj)
  have hd : N (u+m) * M c * num y = N j.b * (N t * M c * num y) := by
    rw [ht,N_add]; ring
  rw [Cut.hit,peel_identity x y hy,hd,Interior.invisible] at he
  unfold Cut.hit
  rwa [show a+(k-s)+(s+c) = a+k+c by omega]

theorem earlier {m d s : ℕ} (x : Bits m) (y : Bits d) (hy : count y = s)
    {cs : List Cut} {i : Cut} {u a c k D : ℕ}
    (old : ∀ j ∈ cs, j.b ≤ u+m)
    (hw : tested (i :: cs) u a c k D (Fin.append x y)) :
    tested cs u a (s+c) (k-s) D x := by
  exact before_tail x y hy old ⟨hw.1, fun j hj => hw.2 j (List.mem_cons_of_mem i hj)⟩

lemma last_slice {m d p s : ℕ} {B v : ℝ} {i : Cut} {cs : List Cut}
    {u a : ℕ} (hf : FreeAt B v d) (hs : s ≤ d) (hd : 0 < d)
    (old : ∀ j ∈ cs, j.b ≤ u+m) (endpt : i.b = u+m+d+p)
    (ha : ((a+m+i.h:ℕ):ℝ) ≤ B*d) (hp : (p:ℝ) ≤ B*d)
    (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (D c k : ℕ) (x : Bits m) :
    prob slope (fun y : Bits d => count y = s ∧
      tested (i :: cs) u a c k D (Fin.append x y)) ≤
    fee d s i.width * (if tested cs u a (s+c) (k-s) D x then 1 else 0) := by
  split
  · rw [mul_one]
    have hx : ((a+count x+i.h:ℕ):ℝ) ≤ B*d :=
      le_trans (by exact_mod_cast (show a+count x+i.h ≤ a+m+i.h by have := count_le x; omega)
        : ((a+count x+i.h:ℕ):ℝ) ≤ ((a+m+i.h:ℕ):ℝ)) ha
    apply le_trans _ (segment hf hs hd (a+count x) c (u+m) p
      (D + N u * M (s+c) * num x) i endpt hx hp hl hu)
    apply prob_mono slope_bias
    rintro y ⟨hy,hk,he⟩
    rw [count_append,hy] at hk
    have h := he i (by simp)
    rw [peel_identity x y hy,← hk,← Nat.add_assoc] at h
    exact ⟨hy,h⟩
  · rename_i hn
    rw [mul_zero,prob_empty slope (fun y h => hn (earlier x y h.1 old h.2))]

/-- The complete joint estimate, uniform in the exterior and the target
count. No power of the segment lengths occurs on the right. -/
theorem peel {B v : ℝ} {D u a L : ℕ} {cs : List Cut}
    (free : ∀ d ≥ D, FreeAt B v d) (fit : Fits B v D u a L cs) (c k Z : ℕ) :
    prob slope (tested (l := L) cs u a c k Z) ≤ cost cs := by
  induction fit generalizing c k with
  | nil l => simpa [cost,volume] using (prob_le_one slope_bias (tested [] u a c k Z (l := l)))
  | @tail m t cs prev old ih =>
    let f (x : Bits m) (y : Bits t) : ℝ :=
      if tested cs u a c k Z (Fin.append x y) then 1 else 0
    rw [prob,E_append]
    change E slope (fun x => E slope (f x)) ≤ _
    rw [E_swap f,← E_const (n := t) slope (cost cs)]
    apply E_mono slope_bias
    intro y
    apply le_trans _ (ih (count y+c) (k-count y))
    apply prob_mono slope_bias (P := fun x => tested cs u a c k Z (Fin.append x y))
    exact fun x hx => before_tail x y rfl old hx
  | @step m d p i cs prev old hb hD hd ha hp hl hu hr ih =>
    rw [cost_cons,split_last]
    apply le_trans _ (mul_le_mul_of_nonneg_right (fee_sum d i.width hr) prev.cost_nonneg)
    rw [sum_mul]
    apply sum_le_sum
    intro s hs
    have hn := fee_nonneg d s ((one_div_pos.mpr (radius_pos v d)).le.trans hl)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (s+c) (k-s)) hn)
    rw [prob,← E_mul]
    apply E_mono slope_bias
    intro x
    exact last_slice (free d hD) (Nat.le_of_lt_succ (mem_range.mp hs)) hd
      old hb ha hp hl hu Z c k x

end
end Collatz.B2
