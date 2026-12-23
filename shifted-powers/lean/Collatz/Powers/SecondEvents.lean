module

public import Collatz.Powers.SecondLaw
public import Collatz.Powers.Counts

/-!
# A single recursion for survival from m^d − 2

At positive times the even first bit already rules out survival. The
remaining half of the parameter block has a prescribed run of ones
and an exactly uniform suffix. The sign tests use the actual iterates.
-/

@[expose] public section

namespace Collatz.Powers.Second

open Finset Function

variable {d m t j k : ℕ}

theorem shifted_sign (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m)
    (hj : 0 < j) (hj' : j ≤ t) :
    let y := m^d-2
    (y < T^[j] y ↔ 2^j < 3^(ones (wordAt d t m) j)) ∧
    (T^[j] y < y ↔ 3^(ones (wordAt d t m) j) < 2^j) ∧ T^[j] y ≠ y := by
  have h2 : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have h3p : 1 < 3^t := Nat.one_lt_pow ht.ne' (by decide)
  have h3 : 3^t < 4^t := Nat.pow_lt_pow_left (by decide) ht.ne'
  have h4 : 4^t ≤ m^d := by
    calc
      4^t = (2^t)^2 := by rw [← Nat.pow_mul,Nat.mul_comm t,Nat.pow_mul]
      _ ≤ m^2 := Nat.pow_le_pow_left hm _
      _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < m) hd
  dsimp only [wordAt]
  rw [ones_bits _ hj']
  exact sign_test (by omega : 3^t-2^t < m^d-2) hj hj'

theorem actual_survival (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m) :
    Survives (m^d-2) t ↔ Safe (wordAt d t m) := by
  constructor
  · intro h j hj hj'
    obtain ⟨he,_,hne⟩ := shifted_sign hd ht hm hj hj'
    exact he.mp (lt_of_le_of_ne (h j hj hj') (Ne.symm hne))
  · intro h j hj hj'
    exact ((shifted_sign hd ht hm hj hj').1.mpr (h j hj hj')).le

theorem actual_endpoint (hd : 2 ≤ d) (ht : 0 < t) (hm : 2^t ≤ m) :
    m^d-2 < T^[t] (m^d-2) ↔ High (wordAt d t m) :=
  (shifted_sign hd ht hm ht le_rfl).1

lemma fails_first {w : Bits t} (ht : 0 < t) (hw : w ⟨0,ht⟩ = false) : ¬ Safe w := by
  intro h
  have h1 := h 1 (by decide) ht
  rw [ones_succ _ ht,hw] at h1
  simp [ones] at h1

theorem even_fails (hd : 0 < d) (hk : 0 < k) {u : ℕ} (hu : 0 < u) (ht : 0 < t) :
    ¬ Safe (wordAt d t (2^k*u)) := by
  apply fails_first ht
  change decide (T^[0] (start d k u) % 2 = 1) = false
  simp [(initial_even hd hk hu).1]

open Classical

noncomputable def survivalCount (d t : ℕ) :=
  ((block t).filter fun m => Survives (m^d-2) t).card

lemma positive_contribution (hd : 0 < d) (ht : 0 < t) (hk : 0 < k) :
    contribution d k t (fun w => if Safe w then 1 else 0) = 0 := by
  have hp : 0 < d*k := Nat.mul_pos hd hk
  have h : ∀ b : Bits (free d k t), ¬Safe (pattern d k t b) := by
    intro b
    apply fails_first ht
    simp [pattern,show 0 < d*k + zeros d by omega,forced,hk.ne']
  simp [contribution,h]

lemma zero_contribution (d t : ℕ) :
    contribution d 0 t (fun w => if Safe w then 1 else 0) =
    2^(t-1-(t-zeros d)) * branchCount checkSafe (zeros d) 0 t := by
  have he : free d 0 t = t-(zeros d+0) := by simp [free]
  let lift : Bits (free d 0 t) → Bits (t-(zeros d+0)) :=
    fun b i => b ⟨i.val,by omega⟩
  have hb : Bijective lift := by
    constructor
    · intro b c h
      funext i
      exact congrFun h ⟨i.val,by omega⟩
    · intro b
      exact ⟨fun i => b ⟨i.val,by omega⟩,rfl⟩
  have hp : ∀ b, pattern d 0 t b = fill t (zeros d) 0 (lift b) := by
    intro b
    funext i
    by_cases hi : i.val < zeros d
    · simp [pattern,fill,forced,hi]
    have hi' : ¬i.val < d*0 + zeros d := by simpa using hi
    have hi'' : ¬i.val < zeros d+0 := by omega
    rw [pattern,dite_eq_right hi',fill,ite_eq_right hi,dite_eq_right hi'']
    dsimp only [lift]
    apply congrArg b
    apply Fin.ext
    simp
  rw [← branch_count,contribution]
  have ht : t-0-1-free d 0 t = t-1-(t-zeros d) := by omega
  rw [ht]
  apply congrArg (fun x : ℕ => 2^(t-1-(t-zeros d)) * x)
  exact Fintype.sum_bijective lift hb _ _ (fun b => by simp only [valid_safe,hp])

/-- Exact number of surviving roots in the dyadic block. There is no
sum over valuations in this formula. -/
theorem compute_survival (hd : 2 ≤ d) (ht : 0 < t) :
    survivalCount d t =
      2^(t-1-(t-zeros d)) * branchCount checkSafe (zeros d) 0 t := by
  have hd' : 0 < d := by omega
  have hc : 0 ∈ range (cutoff d t) := by
    rw [mem_range]
    by_contra hn
    have h := (cutoff_iff hd').mp (le_of_not_gt hn)
    simp only [Nat.mul_zero] at h
    omega
  have hn : ¬ Safe (tail t) := fails_first ht (by simp [tail])
  have hcount : survivalCount d t =
      ∑ m ∈ block t, if Safe (wordAt d t m) then 1 else 0 := by
    rw [survivalCount,card_filter]
    refine sum_congr rfl fun m hm => ?_
    simp only [actual_survival hd ht (mem_Ico.mp hm).1]
  rw [hcount,word_distribution hd' t (fun w => if Safe w then 1 else 0),
    ite_eq_right hn,mul_zero,add_zero,sum_eq_single_of_mem 0 hc,zero_contribution]
  intro k _ hk
  exact positive_contribution hd' ht (Nat.pos_of_ne_zero hk)

theorem survival_paths (hd : 2 ≤ d) (ht : 0 < t) :
    survivalCount d t =
      2^(t-1-(t-zeros d)) *
        paths checkSafe (t-zeros d) (min t (zeros d)) (min t (zeros d)) := by
  have he : prefixOK checkSafe (zeros d) 0 t = true := by
    rw [prefix_iff]
    intro i hi
    have hn : i ≤ zeros d := by omega
    simp only [checkSafe,min_eq_left hn,decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos i with h|h
    · exact Or.inl h
    · exact Or.inr (Nat.pow_lt_pow_left (by decide) h.ne')
  rw [compute_survival hd ht,branchCount,ite_eq_left he]
  simp

theorem sample_fourteen :
    survivalCount 2 14 = 2368 ∧ survivalCount 3 14 = 734 ∧
    survivalCount 4 14 = 3600 := by
  rw [compute_survival (by decide : 2 ≤ 2) (by decide : 0 < 14),
    compute_survival (by decide : 2 ≤ 3) (by decide : 0 < 14),
    compute_survival (by decide : 2 ≤ 4) (by decide : 0 < 14),
    zeros_two,zeros_three,zeros_four]
  decide

end Collatz.Powers.Second
