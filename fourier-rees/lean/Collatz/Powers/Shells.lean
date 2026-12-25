module

public import Collatz.Powers.Uniform
public import Mathlib.Algebra.Order.Floor.Div

/-!
# The full finite distribution of the parity word

The parameter block includes its left endpoint and excludes its right
endpoint. Separate odd offsets after k halvings up to the first all-ones
shell, and keep the rest of the block as a single term.
-/

@[expose] public section

namespace Collatz.Powers

open Finset

variable {d t k L : ℕ}

/-- The dyadic parameter block. -/
def block (t : ℕ) := Ico (2^t) (2^(t+1))

lemma block_card (t : ℕ) : (block t).card = 2^t := by
  rw [block,Nat.card_Ico,Nat.pow_succ]
  omega

/-- Sum over the multiples of 2^k in the original block. -/
def rest (f : ℕ → ℕ) (t k : ℕ) :=
  ∑ i ∈ range (2^(t-k)), f (2^t+2^k*i)

/-- Sum over the inputs of exact order k. -/
def shell (f : ℕ → ℕ) (t k : ℕ) :=
  ∑ i ∈ range (2^(t-k-1)), f (2^t+2^k*(2*i+1))

lemma split_offsets (f : ℕ → ℕ) (hk : k < t) :
    rest f t k = shell f t k + rest f t (k+1) := by
  unfold rest shell
  rw [show t-k = t-(k+1)+1 by omega, Nat.pow_succ',split_range]
  simp only [Nat.pow_succ,Nat.mul_assoc,Nat.add_sub_cancel]
  rw [add_comm]

theorem split_block (f : ℕ → ℕ) (hL : L ≤ t) :
    (∑ m ∈ block t, f m) = (∑ k ∈ range L, shell f t k) + rest f t L := by
  induction L with
  | zero =>
    rw [block,sum_Ico_eq_sum_range,Nat.pow_succ]
    simp [rest,show 2^t*2-2^t = 2^t by omega]
  | succ L ih =>
    rw [ih (by omega),split_offsets f hL,sum_range_succ,Nat.add_assoc]

lemma extract_factor (hk : k ≤ t) (i : ℕ) : 2^t+2^k*i = 2^k*(2^(t-k)+i) := by
  rw [Nat.mul_add,← Nat.pow_add,Nat.add_sub_of_le hk]

lemma shell_index (hk : k < t) (i : ℕ) :
    2^t+2^k*(2*i+1) = 2^k*(2^(t-k)+1+2*i) ∧ (2^(t-k)+1)%2 = 1 := by
  have he : 2 ∣ 2^(t-k) := dvd_pow_self _ (by omega)
  rw [extract_factor hk.le]
  exact ⟨by ring,by omega⟩

def wordAt (d t m : ℕ) : Bits t := bits (m^d-1) t

def allOdd (t : ℕ) : Bits t := fun _ => true

/-- The contribution of one exact valuation shell to a word statistic. -/
noncomputable def contribution (d k t : ℕ) (g : Bits t → ℕ) :=
  2^(t-k-1-free d k t) * ∑ b : Bits (free d k t), g (pattern d k t b)

lemma enough_bits (hd : 0 < d) (k t : ℕ) :
    free d k t = 0 ∨ free d k t + branch d ≤ t-k-1+1 := by
  have he : k ≤ d*k := Nat.le_mul_of_pos_left _ hd
  have := zeros_le d
  unfold free
  omega

lemma free_le (hd : 0 < d) (k t : ℕ) : free d k t ≤ t-k-1 := by
  have := enough_bits hd k t
  have := branch_cases d
  omega

theorem shell_sum (hd : 0 < d) (hk : k < t) (g : Bits t → ℕ) :
    shell (fun m => g (wordAt d t m)) t k = contribution d k t g := by
  have h3 : 3^k%2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  have hb := (shell_index hk 0).2
  unfold contribution
  rw [← odd_uniform hd h3 hb (fun b => g (pattern d k t b)) (enough_bits hd k t)]
  apply sum_congr rfl
  intro i _
  have hu : (2^(t-k)+1+2*i)%2 = 1 := by omega
  change g (wordAt d t (2^t+2^k*(2*i+1))) = _
  rw [wordAt,(shell_index hk i).1,shell_word hd hu]

lemma pure_word (hk : k ≤ t) (he : t ≤ d*k) (i : ℕ) :
    wordAt d t (2^t+2^k*i) = allOdd t := by
  rw [extract_factor hk]
  unfold wordAt
  rw [split_power]
  funext j
  have h : 0 < (2^(t-k)+i)^d := Nat.pow_pos (Nat.add_pos_left (Nat.pow_pos (by decide)) _)
  simp [bits,allOdd,run_ones_odd h (show j.val < d*k by omega)]

theorem tail_sum (hk : k ≤ t) (he : t ≤ d*k) (g : Bits t → ℕ) :
    rest (fun m => g (wordAt d t m)) t k = 2^(t-k) * g (allOdd t) := by
  unfold rest
  simp [pure_word hk he]

def cutoff (d t : ℕ) : ℕ := t ⌈/⌉ d

lemma cutoff_le (hd : 0 < d) (t : ℕ) : cutoff d t ≤ t :=
  (ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left _ hd)

lemma cutoff_iff (hd : 0 < d) : cutoff d t ≤ k ↔ t ≤ d*k := ceilDiv_le_iff_le_mul hd

/-- Exact finite law for every natural-valued statistic of the observed word. -/
theorem word_distribution (hd : 0 < d) (t : ℕ) (g : Bits t → ℕ) :
    (∑ m ∈ block t, g (wordAt d t m)) =
      (∑ k ∈ range (cutoff d t), contribution d k t g) +
      2^(t-cutoff d t) * g (allOdd t) := by
  have hc := cutoff_le hd t
  rw [split_block (fun m => g (wordAt d t m)) hc,tail_sum hc ((cutoff_iff hd).mp le_rfl)]
  congr 1
  exact sum_congr rfl fun k hk => shell_sum hd ((mem_range.mp hk).trans_le hc) g

end Collatz.Powers
