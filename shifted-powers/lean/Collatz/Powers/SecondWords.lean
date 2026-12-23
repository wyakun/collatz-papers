module

public import Collatz.Powers.SecondRun
public import Collatz.Powers.Statistics

/-!
# The second shift, its exact prefixes and counted meeting

All time indices start at zero. When the valuation k is positive,
the second isolated one at d*k+1 occurs only if the prescribed word
reaches it. This is the distinction between odd and even degrees.
-/

@[expose] public section

namespace Collatz.Powers.Second

open Function

variable {d k u j t : ℕ}

/-- The bit at a position inside the prescribed prefix. -/
def forced (d k j : ℕ) : Bool :=
  decide (k = 0 ∨ (0 < j ∧ j < d*k) ∨ j = d*k+1)

/-- The prescribed bits and then the free suffix, truncated at t. -/
noncomputable def pattern (d k t : ℕ) (b : Bits (free d k t)) : Bits t := fun i =>
  if h : i.val < d*k + zeros d then forced d k i.val
  else b ⟨i.val-(d*k + zeros d),by unfold free; omega⟩

lemma positive_forced (hd : 0 < d) (hk : 0 < k) (hu : u%2 = 1)
    (hj : j < d*k + zeros d) :
    T^[j] (start d k u) % 2 =
      if (0 < j ∧ j < d*k) ∨ j = d*k+1 then 1 else 0 := by
  have hdk : 0 < d*k := Nat.mul_pos hd hk
  by_cases h0 : j = 0
  · subst j
    rw [iterate_zero_apply,(initial_even hd hk (by omega : 0 < u)).1,ite_eq_right (by omega)]
  by_cases h : j < d*k
  · rw [ite_eq_left (by omega)]
    exact initial_ones hd hk (by omega) (by omega) h
  by_cases heq : j = d*k
  · subst j
    rw [ite_eq_right (by omega)]
    exact join_even hd hk hu
  have he : d%2 = 0 := by
    by_contra hn
    rw [zeros_odd (by omega : d%2 = 1)] at hj
    omega
  obtain ⟨ho,hz⟩ := even_pair hd he hk hu
  by_cases h1 : j = d*k+1
  · rw [ite_eq_left (by omega),h1,ho]
  rw [ite_eq_right (by omega),show j = j-(d*k+2)+(d*k+2) by omega,iterate_add_apply,hz]
  exact run_zeros_even _ (by omega)

theorem prefix_count (hd : 0 < d) (hk : 0 < k) (hu : u%2 = 1)
    (hj : j ≤ d*k + zeros d) :
    oddCount (start d k u) j =
      min j (d*k) - 1 + if d*k+1 < j then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oddCount,ih (by omega),positive_forced hd hk hu hj]
    split_ifs <;> omega

theorem word_eq (hd : 0 < d) (hu : u%2 = 1) (hu' : k = 0 → 1 < u) (t : ℕ) :
    bits (start d k u) t =
      pattern d k t (bits (suffix d k u) (free d k t)) := by
  funext i
  by_cases h : i.val < d*k+zeros d
  · by_cases hk : k = 0
    · subst k
      obtain ⟨he,hp⟩ := initial_odd hd hu (hu' rfl)
      have hi : i.val < zeros d := by simpa using h
      simp [pattern,hi,forced,bits,he,run_ones_odd hp hi]
    have hp := positive_forced hd (by omega : 0 < k) hu h
    simp only [pattern,dite_eq_left h,forced,bits,hp]
    split_ifs <;> simp_all
  have he : T^[i.val] (start d k u) =
      T^[i.val-(d*k+zeros d)] (suffix d k u) := by
    rw [suffix,← iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt h)]
  simp only [pattern,dite_eq_right h,bits,he]

/-- In even degree and on every even shell there is a meeting at the
specified time, with exactly d*k odd steps on each path. -/
theorem counted_meeting (hd : 0 < d) (he : d%2 = 0) (hk : 0 < k) (hu : u%2 = 1) :
    let n := d*k + zeros d
    T^[n] ((2^k*u)^d-2) = T^[n] ((2^k*u)^d-1) ∧
    oddCount ((2^k*u)^d-2) n = d*k ∧ oddCount ((2^k*u)^d-1) n = d*k := by
  dsimp only
  refine ⟨(even_degree_suffix hd he hk hu).trans (after_prefix hd hu k).symm,?_,?_⟩
  · change oddCount (start d k u) _ = _
    have hz : 2 ≤ zeros d := by rw [zeros_even he]; omega
    have hdk := Nat.mul_pos hd hk
    rw [prefix_count hd hk hu le_rfl,ite_eq_left (by omega)]
    omega
  · rw [← ones_bits _ le_rfl,shell_word hd hu,Powers.pattern]
    erw [ones_fill _ le_rfl]
    simp [ones]

end Collatz.Powers.Second
