module

public import Collatz.Powers.Units
public import Collatz.Basic.Parity

/-!
# Forced runs and the remaining state

The two prescribed runs may be longer than the observation window.
All identities use truncated words, including a suffix of length zero.
-/

@[expose] public section

namespace Collatz.Powers

open Function

variable {d k u j m : ℕ}

lemma run_ones (hm : 0 < m) {q : ℕ} (hj : j ≤ q) :
    T^[j] (2^q*m-1) + 1 = 2^(q-j)*(3^j*m) := by
  induction j with
  | zero =>
    simp only [iterate_zero_apply,Nat.sub_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) hm)
  | succ j ih =>
    have hi := ih (by omega)
    rw [show q-j = q-(j+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc] at hi
    have ho : T^[j] (2^q*m-1)%2 = 1 := by omega
    rw [iterate_succ_apply',Nat.pow_succ]
    have hb := double_T_odd ho
    linarith only [hi,hb]

lemma run_ones_odd (hm : 0 < m) {q : ℕ} (hj : j < q) :
    T^[j] (2^q*m-1) % 2 = 1 := by
  have hh := run_ones hm hj.le
  rw [show q-j = q-j-1+1 by omega,Nat.pow_succ',Nat.mul_assoc] at hh
  omega

lemma run_zeros (m : ℕ) {q : ℕ} (hj : j ≤ q) :
    T^[j] (2^q*m) = 2^(q-j)*m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',ih (by omega),show q-j = q-(j+1)+1 by omega,
      Nat.pow_succ',Nat.mul_assoc,T_even]

lemma run_zeros_even (m : ℕ) {q : ℕ} (hj : j < q) :
    T^[j] (2^q*m) % 2 = 0 := by
  rw [run_zeros m hj.le,show q-j = q-j-1+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  omega

lemma split_power (d k u : ℕ) : (2^k*u)^d = 2^(d*k)*u^d := by
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm k d]

lemma shell_odd (hu : u%2 = 1) (hj : j < d*k) :
    T^[j] ((2^k*u)^d-1)%2 = 1 := by
  rw [split_power]
  exact run_ones_odd (Nat.pow_pos (by omega)) hj

theorem after_ones (hd : 0 < d) (hu : u%2 = 1) (k : ℕ) :
    T^[d*k] ((2^k*u)^d-1) = 2^(zeros d)*afterZeros d (3^k*u) := by
  have hv : (3^k*u)%2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hu))
  apply Nat.add_right_cancel (m := 1)
  rw [afterZeros_exact hd hv,split_power,run_ones (Nat.pow_pos (by omega : 0 < u)) le_rfl,
    Nat.sub_self,Nat.pow_zero,Nat.one_mul,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm k d]

lemma shell_even (hd : 0 < d) (hu : u%2 = 1)
    (hj : d*k ≤ j) (hj' : j < d*k+zeros d) :
    T^[j] ((2^k*u)^d-1)%2 = 0 := by
  rw [← Nat.sub_add_cancel hj,iterate_add_apply,after_ones hd hu]
  exact run_zeros_even _ (by omega)

lemma after_prefix (hd : 0 < d) (hu : u%2 = 1) (k : ℕ) :
    T^[d*k+zeros d] ((2^k*u)^d-1) = afterZeros d (3^k*u) := by
  rw [Nat.add_comm,iterate_add_apply,after_ones hd hu,run_zeros _ le_rfl]
  simp

/-- Start with q ones, then r zeros, then the entire free suffix, cutting
the two prescribed runs off at the word length t if necessary. -/
def fill (t q r : ℕ) (b : Bits (t-(q+r))) : Bits t := fun i =>
  if i.val < q then true else if h : i.val < q+r then false
  else b ⟨i.val-(q+r),by omega⟩

noncomputable def free (d k t : ℕ) := t-(d*k + zeros d)

noncomputable def pattern (d k t : ℕ) (b : Bits (free d k t)) :=
  fill t (d*k) (zeros d) b

theorem shell_word (hd : 0 < d) (hu : u%2 = 1) (k t : ℕ) :
    bits ((2^k*u)^d-1) t =
    pattern d k t (bits (afterZeros d (3^k*u)) (free d k t)) := by
  funext i
  by_cases h : i.val < d*k
  · simp [bits,pattern,fill,h,shell_odd hu h]
  by_cases h' : i.val < d*k+zeros d
  · simp [bits,pattern,fill,h,h',shell_even hd hu (by omega : d*k ≤ i.val) h']
  have he : T^[i.val] ((2^k*u)^d-1) =
      T^[i.val-(d*k+zeros d)] (afterZeros d (3^k*u)) := by
    rw [← after_prefix hd hu k,← iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt h')]
  simp [bits,pattern,fill,h,h',he]

end Collatz.Powers
