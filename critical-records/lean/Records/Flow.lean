module

public import Records.Occupation
public import Records.Numerator

/-! The intercept flow at every bit time. The process is defined on all input words and agrees with the affine intercept on realized paths. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real Function
open Collatz.Bridge (decay decay_pos)

variable {m n i : ℕ} {h a R : ℝ}

def input (w : Bits n) (i : ℕ) : ℝ :=
  if h : i < n then (w ⟨i,h⟩).toNat else 0

def flow (h : ℝ) (w : Bits n) : ℕ → ℝ
  | 0 => h
  | j+1 => ((1+2*input w j)*flow h w j+input w j)/2

def live (a h : ℝ) (w : Bits n) := ∀ j, 0 < j → j ≤ n → a ≤ flow h w j

lemma input_bounds (w : Bits n) (i : ℕ) : 0 ≤ input w i ∧ input w i ≤ 1 := by
  unfold input
  split
  · rename_i hi
    cases w ⟨i,hi⟩ <;> norm_num
  norm_num

lemma flow_nn (hh : 0 ≤ h) (w : Bits n) (j : ℕ) : 0 ≤ flow h w j := by
  induction j with
  | zero => exact hh
  | succ i ih =>
    rw [flow]
    have := (input_bounds w i).1
    positivity

lemma flow_left (x : Bits m) (y : Bits n) (hi : i ≤ m) :
    flow h (Fin.append x y) i = flow h x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hu : input (Fin.append x y) i = input x i := by
      rw [input,input,dite_eq_left (by omega),dite_eq_left (show i < m from hi),
        show (⟨i,by omega⟩ : Fin (m+n)) = Fin.castAdd n (⟨i,hi⟩ : Fin m) from rfl,
        Fin.append_left]
    rw [flow,flow,ih (by omega),hu]

lemma flow_right (x : Bits m) (y : Bits n) (hi : i ≤ n) :
    flow h (Fin.append x y) (m+i) = flow (flow h x m) y i := by
  induction i with
  | zero => exact flow_left x y le_rfl
  | succ i ih =>
    have hu : input (Fin.append x y) (m+i) = input y i := by
      rw [input,input,dite_eq_left (by omega),dite_eq_left (show i < n from hi),
        show (⟨m+i,by omega⟩ : Fin (m+n)) = Fin.natAdd m (⟨i,hi⟩ : Fin n) from rfl,
        Fin.append_right]
    rw [← Nat.add_assoc,flow,flow,hu,ih (by omega)]

lemma live_append {x : Bits m} {y : Bits n} :
    live a h (Fin.append x y) ↔ live a h x ∧ live a (flow h x m) y := by
  constructor
  · intro ht
    exact ⟨fun i hi hi' => (flow_left x y hi') ▸ ht i hi (by omega),
      fun i hi hi' => (flow_right x y hi') ▸ ht (m+i) (by omega) (by omega)⟩
  rintro ⟨hx,hy⟩ i hi hi'
  rcases le_or_gt i m with he|he
  · rw [flow_left x y he]
    exact hx _ hi he
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he.le
  rw [flow_right x y (by omega)]
  exact hy _ (by omega) (by omega)

lemma flow_bits (x : ℕ) (hi : i ≤ n) :
    flow 0 (bits x n) i = offset x i / (2:ℝ)^i := by
  induction i with
  | zero => simp [flow,offset]
  | succ i ih =>
    rw [flow,ih (by omega),input,dite_eq_left (show i < n from hi),offset,pow_succ]
    by_cases he : T^[i] x % 2 = 0
    · simp [bits,he]
      ring
    have ho : T^[i] x % 2 = 1 := by omega
    simp [bits,ho]
    field_simp
    ring

theorem flow_num (w : Bits n) : flow 0 w n = num w/(2:ℝ)^n := by
  obtain ⟨x,rfl⟩ := realize w
  rw [flow_bits x le_rfl,num_bits]

lemma multiplier (w : Bits n) (hi : i < n) :
    exp (log 3*(level w (i+1)-level w i)) = (1+2*input w i)/2 := by
  have he : log 3*(level w (i+1)-level w i) = log 3*input w i - log 2 := by
    rw [mul_sub,mul_comm _ (level w (i+1)),mul_comm _ (level w i)]
    change height slope 1 w (i+1)*log 3 - height slope 1 w i*log 3 = _
    rw [← walk_eq,← walk_eq,walk,walk,ones_succ w hi,input,dite_eq_left hi]
    push_cast
    ring
  rw [he,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),input,dite_eq_left hi]
  cases w ⟨i,hi⟩ <;> norm_num [Real.exp_log (by norm_num : (0:ℝ)<3)]

def term (w : Bits n) (i j : ℕ) := input w j/3 * exp (log 3*(level w i-level w j))

theorem flow_expansion (w : Bits n) (hi : i ≤ n) :
    flow h w i = exp (log 3 * level w i)*h + ∑ j ∈ range i, term w i j := by
  induction i with
  | zero => simp [flow,level]
  | succ i ih =>
    have ht (j : ℕ) : term w (i+1) j = (1+2*input w i)/2 * term w i j := by
      rw [← multiplier w hi,term,term,mul_left_comm,← Real.exp_add]
      congr 2
      ring
    have hu : (1+2*input w i)/2*exp (log 3*level w i) = exp (log 3*level w (i+1)) := by
      rw [← multiplier w hi,← Real.exp_add]
      congr 1
      ring
    have hv : term w (i+1) i = input w i/2 := by
      rw [term,multiplier w hi,input,dite_eq_left (show i < n from hi)]
      cases w ⟨i,hi⟩ <;> norm_num
    rw [flow,ih (by omega),sum_range_succ,hv,← hu]
    have ha := sum_congr (rfl : range i=range i) (fun j _ => ht j)
    rw [ha,← mul_sum]
    ring

end
end Collatz.B2
