module

public import CollatzRank.HighWindow

/-! Sampled peak bounds in integer form with constants 19 and 20.
Here N counts sampled transitions. The last theorem applies to every actual time
between 0 and t N, even when arbitrarily many divisions occur between observations. -/

@[expose] public section
namespace CollatzRank
noncomputable section

private theorem cube_bound {U : ℚ} (hu : 1 ≤ U) {s D : ℕ}
    (h : (2:ℚ)^s ≤ U^2*2^(15*D)) :
    (3/2:ℚ)^s ≤ U^2*2^(10*D) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = ((3/2:ℚ)^3)^s := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((2:ℚ)^2)^s := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2:ℚ)^s)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (U^2*2^(15*D))^2 := pow_le_pow_left₀ (by positivity) h _
    _ = U^4 * 2^(30*D) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 15*D*2 = 30*D by ring]
    _ ≤ U^6 * 2^(30*D) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by decide)) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, show 10*D*3 = 30*D by ring]

variable {X : ℕ → ℤ} {t u : ℕ → ℕ} {b N r : ℕ}

theorem last_low_duration (obs : Observations X t u b N)
    (hr : centralRank (fun i => (X i:ℚ)) (N+1) ≤ r) {j : ℕ} (hj : j ≤ N) :
    ∃ i ≤ j, X i+1 ≤ (X 0+1)*2^(9*(b*r)) ∧
      (2:ℚ)^(b*(j-i)) ≤ ((X 0:ℚ)+1)^2*2^(15*(b*r)) := by
  have hX := obs.pos 0
  have ht : X 0+1 ≤ (X 0+1)*2^(9*(b*r)) :=
    le_mul_of_one_le_right (by omega) (one_le_pow₀ (by decide))
  let S := (Finset.range (j+1)).filter fun i => X i+1 ≤ (X 0+1)*2^(9*(b*r))
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨hi',hxi⟩ := Finset.mem_filter.mp hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
  refine ⟨i,hij,hxi,?_⟩
  by_cases hd : j-i ≤ 3*r
  · have hu : 1 ≤ (X 0:ℚ)+1 := by
      have : (0:ℚ) < X 0 := by exact_mod_cast hX
      linarith
    have hbd : b*(j-i) ≤ 15*(b*r) := by
      rw [show 15*(b*r) = b*(15*r) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (pow_le_pow_right₀ (by norm_num) hbd).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu))
  let L := j-i-1-r
  have hh (k : ℕ) (hk : i+1 ≤ k) (hk' : k ≤ i+1+L) :
      (X 0+1)*2^(9*(b*r)) < X k+1 := by
    by_contra! h
    have hki : k ≤ i := hmax k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by dsimp [L] at hk'; omega), h⟩)
    omega
  have hL : L+1+r = j-i := by dsimp [L]; omega
  rw [← hL]
  exact high_window_duration obs (by omega) hr (by omega) (by omega) hh

theorem observations_peak (obs : Observations X t u b N)
    (hr : centralRank (fun i => (X i:ℚ)) (N+1) ≤ r) :
    ∀ j ≤ N, X j+1 ≤ (X 0+1)^3 * 2^(19*(b*r)) := by
  intro j hj
  obtain ⟨i,hi,hxi,hd⟩ := last_low_duration obs hr hj
  have hu : 1 ≤ (X 0:ℚ)+1 := by
    have : (0:ℚ) < X 0 := by exact_mod_cast obs.pos 0
    linarith
  have hi' : (X i:ℚ)+1 ≤ ((X 0:ℚ)+1)*2^(9*(b*r)) := by exact_mod_cast hxi
  have hp : (0:ℚ) < X i := by exact_mod_cast obs.pos i
  have hq : (X j:ℚ)+1 ≤ ((X 0:ℚ)+1)^3 * 2^(19*(b*r)) := by
    apply (obs.growth i j hi hj).trans
    refine (mul_le_mul (cube_bound hu hd) hi' (by positivity) (by positivity)).trans_eq ?_
    rw [show 19*(b*r) = 10*(b*r)+9*(b*r) by omega, pow_add]
    ring
  exact_mod_cast hq

def observedRank (x : ℤ) (t : ℕ → ℕ) (N : ℕ) : ℕ :=
  centralRank (fun i => (orbit x (t i):ℚ)) (N+1)

/-- The sampled peak bound at actual times of a positive shortcut orbit. -/
theorem sampled_peak {x : ℤ} (hx : 0 < x) (h₀ : t 0 = 0)
    (hb : 1 ≤ b) (ht : ∀ i < N, t i + b ≤ t (i+1))
    (ho : ∀ i < N, oddCount x (t (i+1)) - oddCount x (t i) ≤ b) :
    ∀ j ≤ N, orbit x (t j)+1 ≤ (x+1)^3 * 2^(19*(b*observedRank x t N)) := by
  have he := observations_peak (sample_observations hx hb ht ho)
    (show centralRank _ _ ≤ observedRank x t N from le_rfl)
  rwa [h₀, orbit] at he

/-- Every observation interval is covered, not just its endpoints. -/
theorem sampled_full_peak {x : ℤ} (hx : 0 < x) (h₀ : t 0 = 0)
    (hb : 1 ≤ b) (ht : ∀ i < N, t i + b ≤ t (i+1))
    (ho : ∀ i < N, oddCount x (t (i+1)) - oddCount x (t i) ≤ b) :
    ∀ j ≤ t N, orbit x j+1 ≤ (x+1)^3 * 2^(20*(b*observedRank x t N)) := by
  intro j hj
  let S := (Finset.range (N+1)).filter fun i => t i ≤ j
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨hi',htj⟩ := Finset.mem_filter.mp hi
  have hin : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
  have hcount : oddCount x j - oddCount x (t i) ≤ b := by
    by_cases he : i = N
    · subst i
      rw [show j = t N by omega, Nat.sub_self]
      omega
    have hnext : j ≤ t (i+1) := by
      by_contra! h
      have : i+1 ≤ i := hmax _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),h.le⟩)
      omega
    have := oddCount_mono x hnext
    have := ho i (by omega)
    omega
  let D := b*observedRank x t N
  have hbd : b ≤ D := Nat.le_mul_of_pos_right _ (sample_rank_pos (sample_observations hx hb ht ho))
  have he : (3/2:ℚ)^(oddCount x j - oddCount x (t i)) ≤ 2^D :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3/2:ℚ) ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) (hcount.trans hbd))
  have hq : (orbit x (t i):ℚ)+1 ≤ ((x:ℚ)+1)^3 * 2^(19*D) := by
    exact_mod_cast sampled_peak hx h₀ hb ht ho i hin
  have hp : (0:ℚ) < orbit x (t i) := by exact_mod_cast orbit_pos hx _
  have htop : (orbit x j:ℚ)+1 ≤ ((x:ℚ)+1)^3*2^(20*D) := by
    apply (shortcut_window_growth hx htj).trans
    refine (mul_le_mul he hq (by positivity) (by positivity)).trans_eq ?_
    rw [show 20*D = D+19*D by omega, pow_add]
    ring
  exact_mod_cast htop

end
end CollatzRank
