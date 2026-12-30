module

public import Energy.Increment.Stabilize
public import Energy.Increment.Endpoint

@[expose] public section

/-! Choose the initial level on the sixth-root scale. Rapid errors at
that level are small enough after returning to the full depth. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

lemma select_level {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    ∃ k : ℕ, 2*k ≤ m ∧ k^(2*j) < m ∧ m ≤ (k+1)^(2*j) := by
  have hp : 2*j ≠ 0 := by omega
  have hx : ∃ k : ℕ, m ≤ (k+1)^(2*j) :=
    ⟨m,(Nat.le_succ m).trans (Nat.le_self_pow hp (m+1))⟩
  let k := Nat.find hx
  have hu : k^(2*j) < m := by
    rcases k.eq_zero_or_pos with h|h
    · rwa [h,zero_pow hp]
    have hv : ¬ m ≤ (k-1+1)^(2*j) := Nat.find_min hx (show k-1 < k by omega)
    rw [Nat.sub_add_cancel h] at hv
    exact lt_of_not_ge hv
  refine ⟨k,?_,hu,Nat.find_spec hx⟩
  rw [pow_mul] at hu
  have hl := (Nat.le_self_pow hj.ne' (k^2)).trans_lt hu
  nlinarith

lemma small_error {e : ℕ → ℝ} (he : Rapid e) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m k : ℕ, 0 < m → m ≤ (k+1)^(2*j) →
      ∀ t : ℝ, t ≤ m → 0 ≤ t → t*e k ≤ D/m := by
  obtain ⟨D,hD,h⟩ := he ((2*j)*2)
  refine ⟨D,hD,fun m k hm hk t ht ht' => ?_⟩
  have hm' : (0:ℝ) < m := by positivity
  have hs : (m:ℝ) ≤ scale k^(2*j) := by unfold scale;exact_mod_cast hk
  rw [le_div_iff₀ hm']
  calc
    _ ≤ (m:ℝ)*|e k| *m := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_abs_self _) ht').trans (mul_le_mul_of_nonneg_right
        ht (abs_nonneg _))) hm'.le
    _ = |e k| *(m:ℝ)^2 := by ring
    _ ≤ |e k| *(scale k^(2*j))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm'.le hs 2) (abs_nonneg _)
    _ ≤ D := by rw [← pow_mul];exact h k

lemma sixth_root {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 2*k ≤ m ∧ short m k ∧ m ≤ (k+1)^(2*3) := by
  obtain ⟨k,hk,hl,hu⟩ := select_level hm (by decide : (0:ℕ) < 3)
  refine ⟨k,hk,?_,hu⟩
  have hn : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have hp := zero_lt_one.trans_le hn
  rw [short,unit,← div_eq_mul_inv,div_le_iff₀ hp]
  rcases k.eq_zero_or_pos with he|he
  · rw [he,scale,Nat.cast_zero,zero_add,one_pow]
    linarith
  have hs : scale k ≤ 2*(k:ℝ) := by unfold scale;linarith [(by exact_mod_cast he : (1:ℝ) ≤ k)]
  have hv : (k:ℝ)^3 ≤ √(m:ℝ) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul,show 3*2=2*3 by rfl]
    exact_mod_cast hl.le
  apply (pow_le_pow_left₀ (scale_pos _).le hs 3).trans
  linarith

theorem directed_rate (hm : Mixing) (hP : PairMoment) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 → ∀ m : ℕ, 0 < m →
    |directed m (height p m) s - sideLimit p s / √(m:ℝ)| ≤ A/m := by
  obtain ⟨A,hA,e,hr,ha⟩ := cost hm hP
  obtain ⟨B,hB,hb⟩ := precise_distance hm hP
  obtain ⟨f,hf,h'⟩ := side_stabilizes hm hP
  obtain ⟨C,hC,hc⟩ := small_error hr 3
  obtain ⟨D,hD,hd⟩ := small_error hf 3
  refine ⟨A+C+B+D,by positivity,fun p hp s hsig m h0 => ?_⟩
  obtain ⟨k,hk,hs,hu⟩ := sixth_root h0
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast h0
  have hm0 : (0:ℝ) < m := by positivity
  have hs' := one_le_sqrt.mpr hm'
  have ht := unit_pos h0
  have hv : unit m ≤ m := (inv_le_one_of_one_le₀ hs').trans hm'
  have hw := hd m k h0 hu (unit m) hv ht.le
  have hc' := hc m k h0 hu (√(m:ℝ)) (by nlinarith [sq_sqrt hm0.le]) (sqrt_nonneg _)
  have hd' : |unit m*sidePeak p k s - sideLimit p s / √(m:ℝ)| ≤ D/m := by
    rw [div_eq_mul_inv,← unit,mul_comm (sideLimit p s),← mul_sub,abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left ((h' p hp s hsig).2 k) ht.le).trans hw
  have h1 := ha p hp s hsig k (m-k) (by omega)
  have h2 := hb p hp s hsig (m-k) k (by omega) (by omega) (by
    rw [Nat.sub_add_cancel (by omega : k ≤ m)];exact hs)
  rw [Nat.sub_add_cancel (by omega : k ≤ m)] at h1 h2
  apply ((abs_sub_le _ _ _).trans (add_le_add h1
    ((abs_sub_le _ _ _).trans (add_le_add h2 hd')))).trans
  simp only [add_div]
  linarith only [hc']

theorem sharp_rate (hm : Mixing) (hP : PairMoment) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, Family p → ∀ m : ℕ, 0 < m →
    |deviationAt p m - limitPeak p / √(m:ℝ)| ≤ A/m := by
  obtain ⟨A,hA,ha⟩ := directed_rate hm hP
  refine ⟨A,hA,fun p hp m h0 => ?_⟩
  rw [deviationAt,distance_max (height_interval hp m),limit_max hm hP hp,
    ← max_div_div_right (sqrt_nonneg _)]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (ha p hp 1 abs_one m h0)
    (ha p hp (-1) (by norm_num) m h0))

end
end Energy.Increment.Grid
