module

public import Records.Bridges
public import Collatz.Bridge.Fold

/-! First passage on the original input bits. Heights are measured in units of log 3. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Collatz.Bridge (decay decay_pos decay_sum rt_compare)
open Real

variable {n m j k : ℕ} {R x y : ℝ}

def level (w : Bits n) (i : ℕ) := height slope 1 w i

def dropAt (R : ℝ) (w : Bits n) :=
  level w n < -R ∧ ∀ i < n, -R ≤ level w i

lemma level_last (w : Bits n) : level w n = count w - n*slope := by
  simp [level,height,count]

lemma level_left (a : Bits m) (b : Bits n) (h : j ≤ m) :
    level (Fin.append a b) j = level a j := by simp [level,height,ones_append_left a b h]

lemma level_right (a : Bits m) (b : Bits n) (h : j ≤ n) :
    level (Fin.append a b) (m+j) = level a m + level b j :=
  height_append a b h

lemma dropAt.before (hR : 0 ≤ R) {w : Bits n} (h : dropAt R w) :
    0 < n ∧ -R-1 < level w n ∧ Above slope 1 (R+1) w := by
  cases n with
  | zero =>
    have hx := h.1
    simp [level] at hx
    linarith
  | succ n =>
    have ht := h.2 n (by omega)
    have he : -R-1 < level w (n+1) := by
      simp only [level,height,one_mul,ones_succ w (Nat.lt_succ_self n)] at ht ⊢
      push_cast
      linarith [slope_bias.2,Nat.cast_nonneg (α := ℝ) (w ⟨n,Nat.lt_succ_self n⟩).toNat]
    refine ⟨by omega,he,?_⟩
    intro i hi
    change 0 ≤ R+1+level w i
    rcases hi.eq_or_lt with rfl|hl
    · linarith
    linarith [h.2 i hl]

def constantB := 72 / varBit slope^3

lemma constantB_pos : 0 < constantB :=
  div_pos (by norm_num) (pow_pos (varBit_pos slope_bias) _)

/-- A half-open height interval of length one has at most one possible endpoint. -/
lemma unit_cost (hx : 0 ≤ x) (hy : 0 ≤ y) (P : Bits n → Prop)
    (h : ∀ w, P w → Above slope 1 x w ∧ y ≤ x+level w n ∧ x+level w n < y+1) :
    prob slope P ≤ constantB*(x+1)*(y+2)*decay n := by
  have hc := constantB_pos
  by_cases he : ∃ w, P w
  · obtain ⟨u,hu⟩ := he
    obtain ⟨_,h₁,h₂⟩ := h u hu
    let z := x + level u n
    have hz : 0 ≤ z := hy.trans h₁
    have hh : prob slope P ≤ prob slope (fun w : Bits n => Rates.Bridge slope x z w) := by
      apply prob_mono slope_bias
      intro w hw
      obtain ⟨ha,hb,hd⟩ := h w hw
      refine ⟨ha,?_⟩
      have he : count w = count u := by
        rw [level_last] at hb hd h₁ h₂
        have hw' : (count w:ℝ) < count u + (1:ℕ) := by push_cast; linarith
        have hu' : (count u:ℝ) < count w + (1:ℕ) := by push_cast; linarith
        have h₃ : count w < count u + 1 := by exact_mod_cast hw'
        have h₄ : count u < count w + 1 := by exact_mod_cast hu'
        omega
      change x+level w n=x+level u n
      rw [level_last,level_last,he]
    apply hh.trans
    rw [decay,← div_eq_mul_one_div,le_div_iff₀ (pow_pos (rt_pos _) _)]
    apply (ballot slope_bias hx hz n).trans
    have h' : z+1 ≤ y+2 := by unfold z; linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ constantB*(x+1)))
    unfold constantB
    exact le_of_eq (by ring)
  rw [prob_empty _ (fun w hw => he ⟨w,hw⟩)]
  have := decay_pos n
  positivity

theorem drop_cost (hR : 0 ≤ R) (n : ℕ) :
    prob slope (dropAt R (n := n)) ≤ constantB*(R+1+1)*(0+2)*decay n := by
  apply unit_cost (by linarith) le_rfl
  intro w h
  obtain ⟨_,hx,hy⟩ := h.before hR
  exact ⟨hy,by linarith,by linarith [h.1]⟩

lemma decay_short {n j : ℕ} (hj : 2*j ≤ n) : decay (n-j) ≤ 8 * decay n := by
  rw [decay,decay,← div_eq_mul_one_div,div_le_div_iff₀ (pow_pos (rt_pos _) _) (pow_pos (rt_pos _) _)]
  have hh := pow_le_pow_left₀ (rt_pos n).le (rt_compare hj) 3
  rw [mul_pow] at hh
  linarith

def totalDecay := ∑' i, decay i

lemma decay_range (n : ℕ) : ∑ i ∈ range n, decay i ≤ totalDecay :=
  decay_sum.sum_le_tsum _ (fun i _ => (decay_pos i).le)

lemma total_pos : 0 < totalDecay :=
  lt_of_lt_of_le (by simpa using decay_pos 0 : 0 < ∑ i ∈ range 1, decay i) (decay_range _)

theorem convolution (n : ℕ) :
    ∑ j ∈ range (n+1), decay j * decay (n-j) ≤ 16 * totalDecay * decay n := by
  rw [Collatz.Bridge.split_range n]
  have h (k : ℕ) (hk : ∀ j < k, 2*j ≤ n) :
      ∑ j ∈ range k, decay j * decay (n-j) ≤ totalDecay * (8*decay n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (decay_range k)
      (mul_nonneg (by norm_num) (decay_pos _).le))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (decay_short (hk i (mem_range.mp hi))) (decay_pos i).le
  have hr : (∑ j ∈ range (Collatz.Bridge.rear n), decay (n-j)*decay (n-(n-j))) =
      ∑ j ∈ range (Collatz.Bridge.rear n), decay j * decay (n-j) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.sub_sub_self (by have := Collatz.Bridge.rear_short (mem_range.mp hj); omega),mul_comm]
  rw [hr]
  linarith only [h (Collatz.Bridge.front n) (fun _ hj => Collatz.Bridge.front_short hj),
    h (Collatz.Bridge.rear n) (fun _ hj => Collatz.Bridge.rear_short hj)]

end
end Collatz.B2
