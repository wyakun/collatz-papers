module

public import Collatz.Powers.SecondWords

/-!
# Exact parity distribution for m^d − 2

This is the second parity law in the paper on first descent. Every
statement counts a finite set of integer parameters and their actual
shortcut iterates. In particular the layers with an incomplete prefix
are included in the distribution.
-/

@[expose] public section

namespace Collatz.Powers.Second

open Function Finset

variable {d n k r b t m j : ℕ}

lemma triple_cancel (x y n : ℕ) :
    3*x+1 ≡ 3*y+1 [MOD 2^n] ↔ x ≡ y [MOD 2^n] := by
  have hc : Nat.Coprime (2^n) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc (h.add_right_cancel' 1),
    fun h => (h.mul_left 3).add_right 1⟩

/-- The same suffix precision as for the shift by one. On the odd shell
the condition on u and v excludes m = 1, outside every positive time block. -/
theorem suffix_mod_iff (hd : 0 < d) (k : ℕ) {u v : ℕ}
    (hu : u%2 = 1) (hv : v%2 = 1) (hu' : 1 < u) (hv' : 1 < v) (n : ℕ) :
    suffix d k u ≡ suffix d k v [MOD 2^n] ↔
      afterZeros d (3^k*u) ≡ afterZeros d (3^k*v) [MOD 2^n] := by
  by_cases hk : k = 0
  · subst k
    have hc : Nat.Coprime (2^n) (3^(zeros d)) :=
      ((by decide : Nat.Coprime 2 3).pow_left n).pow_right _
    simp only [pow_zero,one_mul]
    constructor
    · intro h
      have he := h.add_right 1
      rw [odd_suffix hd hu hu',odd_suffix hd hv hv'] at he
      exact Nat.ModEq.cancel_left_of_coprime hc he
    intro h
    have he := h.mul_left (3^(zeros d))
    rw [← odd_suffix hd hu hu',← odd_suffix hd hv hv'] at he
    exact he.add_right_cancel' 1
  have hp : 0 < k := by omega
  by_cases ho : d%2 = 1
  · rw [← odd_degree_suffix ho hp hu,← odd_degree_suffix ho hp hv,triple_cancel]
  have he : d%2 = 0 := by omega
  rw [even_degree_suffix hd he hp hu,even_degree_suffix hd he hp hv]

theorem suffix_uniform (hd : 0 < d) (k : ℕ) (hb : b%2 = 1) (hb' : 1 < b)
    (g : Bits n → ℕ) (hr : n = 0 ∨ n + branch d ≤ r+1) :
    (∑ i ∈ range (2^r), g (bits (suffix d k (b+2*i)) n)) =
        2^(r-n) * ∑ w : Bits n, g w := by
  rcases hr with hn|hr
  · exact uniform_empty _ g hn _
  have h3 : 3^k%2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  have hc : ∀ (a l : ℕ), a%2 = 1 → 1 < a → n ≤ l →
      (∑ i ∈ range (2^l), g (bits (suffix d k (a+2^(branch d)*i)) n)) =
        2^(l-n) * ∑ w : Bits n, g w := by
    intro a l ha ha' hl
    apply uniform_range _ _ _ hl
    intro i j
    have odd : ∀ i, (a+2^(branch d)*i)%2 = 1 := by
      intro x
      have ho := progression_odd (by decide : 1%2 = 1) ha d x
      simpa only [one_mul] using ho
    rw [bits_iff,suffix_mod_iff hd k (odd i) (odd j) (by omega) (by omega),
      progression_precision hd h3 ha]
  rcases branch_cases d with he|he
  · simpa only [he,Nat.pow_one] using hc b r hb hb' (by omega)
  obtain _|r := r
  · omega
  rw [Nat.pow_succ',split_range]
  have h₁ := hc b r hb hb' (by omega)
  have h₂ := hc (b+2) r (by omega) (by omega) (by omega)
  have h₃ : ∀ i : ℕ, b+2*(2*i) = b+2^(branch d)*i := fun i => by rw [he];ring
  have h₄ : ∀ i : ℕ, b+2*(2*i+1) = b+2+2^(branch d)*i := fun i => by rw [he];ring
  simp_rw [h₃,h₄,h₁,h₂]
  rw [show r+1-n = r-n+1 by omega,Nat.pow_succ]
  ring

def wordAt (d t m : ℕ) := bits (m^d-2) t

def tail (t : ℕ) : Bits t := fun i => decide (0 < i.val)

noncomputable def contribution (d k t : ℕ) (g : Bits t → ℕ) :=
  2^(t-k-1-free d k t) * ∑ b : Bits (free d k t), g (pattern d k t b)

theorem shell_sum (hd : 0 < d) (hk : k < t) (g : Bits t → ℕ) :
    shell (fun m => g (wordAt d t m)) t k = contribution d k t g := by
  have hb := (shell_index hk 0).2
  have hb' : 1 < 2^(t-k)+1 := Nat.lt_add_of_pos_left (Nat.pow_pos (by decide))
  unfold contribution
  rw [← suffix_uniform hd k hb hb' (fun b => g (pattern d k t b)) (enough_bits hd k t)]
  apply sum_congr rfl
  intro i _
  have hu : (2^(t-k)+1+2*i)%2 = 1 := by omega
  change g (wordAt d t (2^t+2^k*(2*i+1))) = _
  rw [wordAt,(shell_index hk i).1]
  exact congrArg g (word_eq hd hu (fun _ => by omega) t)

lemma pure_word (hd : 0 < d) (hk : k ≤ t) (he : t ≤ d*k) (i : ℕ) :
    wordAt d t (2^t+2^k*i) = tail t := by
  rw [extract_factor hk]
  funext j
  have hdk : 0 < d*k := lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) he
  have hk' : 0 < k := Nat.pos_of_mul_pos_left hdk
  have hu : 0 < 2^(t-k)+i := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  change decide (T^[j.val] (start d k (2^(t-k)+i)) % 2 = 1) = decide (0 < j.val)
  by_cases hj : j.val = 0
  · simp [hj,(initial_even hd hk' hu).1]
  simp [initial_ones hd hk' hu (by omega : 0 < j.val) (by omega),show 0 < j.val by omega]

/-- Full word law, with a fair suffix on each layer and an even first
step followed by ones on the tail. -/
theorem word_distribution (hd : 0 < d) (t : ℕ) (g : Bits t → ℕ) :
    (∑ m ∈ block t, g (wordAt d t m)) =
      (∑ k ∈ range (cutoff d t), contribution d k t g) +
      2^(t-cutoff d t) * g (tail t) := by
  have hc := cutoff_le hd t
  have he : t ≤ d * cutoff d t := (cutoff_iff hd).mp le_rfl
  rw [split_block (fun m => g (wordAt d t m)) hc]
  congr 1
  · exact sum_congr rfl fun k hk => shell_sum hd ((mem_range.mp hk).trans_le hc) g
  simp [rest,pure_word hd hc he]

end Collatz.Powers.Second
