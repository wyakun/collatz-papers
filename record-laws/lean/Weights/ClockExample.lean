module

public import Weights.Clock
public import Histories.Ones

/-! A kernel-checked equality case at depth thirteen. Branches of the
Bellman recurrence stop as soon as the universal upper bound is enough.
No header or witness from the potential calculation is used. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset

noncomputable section

variable {x y n b i : ℕ}

def upTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f (k+1) && upTo f k

lemma taken {f : ℕ → Bool} {k a : ℕ} (h : upTo f k = true) (ha : 0 < a) (hk : a ≤ k) :
    f a = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [upTo,Bool.and_eq_true] at h
    rcases hk.eq_or_lt with rfl|hu
    · exact h.1
    exact ih h.2 (by omega)

def cut (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,y,v =>
    decide (2^m * 3^(n+1) ≤ (v+2^m)*2^(n+1)) ||
    upTo (fun a =>
      if 2^a*y%3 = 1 then
        decide (2^m ≤ 2^a*v) && cut m n ((2^a*y-1)/3) ((2^a*v-2^m)/3)
      else true) (n+3)

def backward : ℕ → ℕ → List ℕ → Bool
  | x,y,[] => decide (x=y)
  | x,y,a::l =>
    let z := (2^a*y-1)/3
    decide (y%2 = 1 ∧ 2^a*y = 3*z+1) && backward x z l

lemma backward_ok {l : List ℕ} (h : backward x y l = true) :
    U^[l.length] x = y ∧ dur l.length x = l.sum := by
  induction l generalizing y with
  | nil =>
    simp only [backward,decide_eq_true_eq] at h
    exact ⟨h,rfl⟩
  | cons a l ih =>
    simp only [backward,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hu,he⟩ := Squares.Distances.step_values h.1.2 h.1.1
    obtain ⟨hu',he'⟩ := ih h.2
    rw [List.length_cons,iterate_succ_apply',dur_succ,hu',he',hu,he,List.sum_cons,add_comm]
    exact ⟨rfl,rfl⟩

lemma done_here {m v : ℕ} (hy : y%2 = 1)
    (h : 2^m * 3^n ≤ (v+2^m) * 2^n) :
    (2:ℝ)^m * table n y ≤ v := by
  have hh : (2:ℝ)^m * 3^n ≤ (v+2^m) * 2^n := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_left (table_bound hy n) (by positivity : (0:ℝ) ≤ 2^m)).trans
  rw [div_pow,mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add]
  exact (div_le_iff₀ (by positivity)).mpr hh

lemma lift_cut {m v a : ℕ} (h : 2^m ≤ 2^a*v)
    (hb : (2:ℝ)^m * table n y ≤ (((2^a*v-2^m)/3:ℕ):ℝ)) :
    (2:ℝ)^m * up a (table n y) ≤ v := by
  have hd : (3:ℝ) * (((2^a*v-2^m)/3:ℕ):ℝ) ≤ 2^a*v-2^m := by
    have hu : 3 * ((2^a*v-2^m)/3) ≤ 2^a*v-2^m := Nat.mul_div_le _ _
    have ho := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [Nat.cast_sub h] at ho
    push_cast at ho
    exact ho
  rw [up,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hd,hb]

theorem cut_sound {m v : ℕ} (hy : y%2 = 1) (h : cut m n y v = true) :
    (2:ℝ)^m * table n y ≤ v := by
  induction n generalizing y v with
  | zero => simp [table]
  | succ n ih =>
    rw [cut,Bool.or_eq_true] at h
    rcases h with h|h
    · exact done_here hy (of_decide_eq_true h)
    obtain ⟨a,ha,hw⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr
      (by omega : n+4 ≠ 0)) (entry (table n) y)
    rw [table,hw,entry]
    split
    · rename_i hl
      have hi := taken h hl.1 (show a ≤ n+3 from Nat.le_of_lt_succ (mem_range.mp ha))
      simp only [ite_eq_left hl.2,Bool.and_eq_true,decide_eq_true_eq] at hi
      exact lift_cut hi.1 (ih (legal_step hl).1 hi.2)
    rw [mul_zero]
    exact Nat.cast_nonneg _

theorem example_orbit : U^[13] 961634209 = 2855725 ∧ dur 13 961634209 = 29 :=
  backward_ok (l := [4,2,1,2,4,2,1,2,4,2,1,2,2]) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem cut13 : cut 29 13 2855725 148175693 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem cut12 : cut 29 12 2855725 148175692 = true := by decide +kernel

lemma example_bias :
    (2:ℝ)^29 * bias 13 961634209 = 148175693 := by
  rw [bias,example_orbit.1,Histories.gain,example_orbit.2]
  norm_num

theorem example_win : Win 13 961634209 := by
  have ho : 961634209%2 = 1 := by decide
  have hp : 2855725%2 = 1 := by decide
  refine ⟨ho,le_antisymm ((Histories.actual ho 13).le_table le_rfl) ?_,?_⟩
  · rw [example_orbit.1]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^29)
    rw [example_bias]
    exact (cut_sound hp cut13).trans_eq (by norm_num)
  change table 12 (U^[13] 961634209) < bias 13 961634209
  rw [example_orbit.1]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^29)
  rw [example_bias]
  exact (cut_sound hp cut12).trans_lt (by norm_num)

theorem example_label : 961634209 ∈ labels 13 := by
  apply mem_labels.mpr
  refine ⟨example_win,?_⟩
  rw [example_orbit.1]
  decide

theorem example_height : (2:ℝ)^29 * table 13 2855725 = 148175693 := by
  have h := example_win.2.1
  rw [example_orbit.1] at h
  rw [← h,example_bias]

theorem scale_minimal {m : ℕ} (h : ∃ v : ℕ, (2:ℝ)^m * table 13 2855725 = v) :
    29 ≤ m := by
  by_contra! hm
  obtain ⟨v,hv⟩ := h
  have h₀ : (2:ℝ)^(29-m) * v = 148175693 := by
    rw [← hv,← mul_assoc,← pow_add,Nat.sub_add_cancel hm.le,example_height]
  have hd : 2^(29-m)*v = 148175693 := by exact_mod_cast h₀
  have ht : 2 ∣ 148175693 := hd ▸ dvd_mul_of_dvd_left
    (show 2 ∣ 2^(29-m) from dvd_pow_self _ (by omega)) v
  omega

end
end Clock
end Collatz.Weights
